# Builds the tcc-wasm kit with TinyCC. See README.md.
TCC ?= tcc
CC ?= cc
CFLAGS = -std=c99 -Wall -Werror -Isrc
CLANG_FLAGS = -std=c99 -Wall -Wextra -Wswitch-enum -Werror -fsyntax-only -Isrc
# S8 U5 k3d3 (Q-S8-39 RULED (a)): cc -O2 on the TFHE tools must match tcc and
# Wasm bit-for-bit: no FMA contraction (src/wasm.c:4057) and no sincos fusion
# in tfhe_fft_init (macOS arm64 ___sincos_stret differs by 1 ULP on 8 sin entries).
CC_O2 = -O2 -ffp-contract=off -fno-builtin-sin -fno-builtin-cos
FRONT = src/front/base.c src/front/lexer.c src/front/parser.c src/front/fmt.c src/front/front.c src/front/eval.c src/front/check.c src/front/lower.c src/front/poseidon2.c src/front/sha512.c src/front/ed25519.c src/front/tfhe.c src/front/fhe.c src/front/tshare.c src/front/squash.c
TARGET = src/wasm.c
SRC = src/main.c src/mcp.c $(FRONT) $(TARGET)
FRONT_TOOL = test/fronttool.c $(filter-out src/front/front.c src/front/lower.c,$(FRONT))
CHECK_TOOL = test/checktool.c src/mcp.c $(FRONT) src/front/tdec.c src/front/tkeygen.c src/front/mpctrans.c src/front/mpcbcast.c src/front/mpcfault.c $(TARGET) build/domain.c
SQUASH_TOOL = test/squashtool.c src/front/squash.c src/front/tdec.c src/front/tfhe.c src/front/tshare.c src/front/sha512.c
MPC_TOOL = test/mpctool.c src/front/tkeygen.c src/front/squash.c src/front/tdec.c src/front/fhe.c src/front/tfhe.c src/front/tshare.c src/front/sha512.c src/front/ed25519.c src/front/mpctrans.c src/front/mpcbcast.c src/front/mpcfault.c
ZK_TOOL = test/zktool.c src/front/zk.c src/front/zkread.c src/front/squash.c src/front/tdec.c src/front/tfhe.c src/front/tshare.c src/front/sha512.c src/front/poseidon2.c src/front/tkeygen.c src/front/fhe.c
LIG_TOOL = test/ligtool.c src/front/fr.c src/front/ntt.c src/front/merkle.c src/front/lig.c src/front/ed25519.c $(filter-out test/zktool.c,$(ZK_TOOL))
LIG_ZK = $(ZK_TOOL) src/front/fr.c src/front/ntt.c src/front/merkle.c src/front/lig.c
MCP_TOOL = test/mcptool.c src/mcp.c src/front/base.c
TOKCOUNT = test/tokcount.c
MPC_MAL_TOOL = test/mpcmaltool.c src/front/mpczk.c src/front/mpctrans.c src/front/mpcbcast.c src/front/mpcfault.c src/front/ed25519.c $(filter-out test/zktool.c,$(LIG_ZK))
HEADERS = $(wildcard src/*.h src/front/*.h)

.PHONY: build check check-clang check-lig check-node check-squash check-mpc check-mpc-mal clean lig-fixture

build: build/langc build/fronttool

build/domain.c: domain/domain.lang gen/embed.c
	mkdir -p build
	$(TCC) -run gen/embed.c domain/domain.lang build/domain.c

build/langc: $(SRC) $(HEADERS) build/domain.c
	$(TCC) $(CFLAGS) -o build/langc $(SRC) build/domain.c

build/fronttool: $(FRONT_TOOL) $(HEADERS)
	mkdir -p build
	$(TCC) $(CFLAGS) -o build/fronttool $(FRONT_TOOL)

# The `langc mcp` test tool (S9 U4, Q-S9-3): it drives build/langc mcp over pipes.
build/mcptool: $(MCP_TOOL) $(HEADERS)
	mkdir -p build
	$(TCC) $(CFLAGS) -o build/mcptool $(MCP_TOOL)

# The token baseline tool (S9 U5, Q-S9-6): it gives the table of docs/TOKEN-BASELINE.md.
build/tokcount: $(TOKCOUNT)
	mkdir -p build
	$(TCC) $(CFLAGS) -o build/tokcount $(TOKCOUNT)

build/checktool: $(CHECK_TOOL) src/main.c $(HEADERS)
	$(TCC) $(CFLAGS) -o build/checktool $(CHECK_TOOL)

build/zktool: $(ZK_TOOL) $(HEADERS)
	mkdir -p build
	$(TCC) $(CFLAGS) -o build/zktool $(ZK_TOOL)

build/squashtool: $(SQUASH_TOOL) $(HEADERS) Makefile
	mkdir -p build
	$(CC) $(CFLAGS) $(CC_O2) -o build/squashtool $(SQUASH_TOOL)

build/mpctool: $(MPC_TOOL) $(HEADERS) Makefile
	mkdir -p build
	$(CC) $(CFLAGS) $(CC_O2) -o build/mpctool $(MPC_TOOL)

# The Ligero back end (S7 L1 on): the unit rows of fr, ntt and merkle, cc -O2.
build/ligtool: $(LIG_TOOL) $(HEADERS) test/wkframe.h test/nodetr.h test/lig-gopenksk.txt Makefile
	mkdir -p build
	$(CC) $(CFLAGS) $(CC_O2) -o build/ligtool $(LIG_TOOL)

# The second build of test/zktool.c: the Ligero rows at the finish point (S7 L4, Q-CL-1), cc -O2.
build/ligzk: $(LIG_ZK) $(HEADERS) test/wkframe.h test/nodetr.h Makefile
	mkdir -p build
	$(CC) $(CFLAGS) $(CC_O2) -DZK_LIG -o build/ligzk $(LIG_ZK)

# The S8b malicious-security MPC attack matrix + S7 Ligero ZK proof hooks (U4, Q-S8b-7), cc -O2.
build/mpcmaltool: $(MPC_MAL_TOOL) $(HEADERS) Makefile
	mkdir -p build
	$(CC) $(CFLAGS) $(CC_O2) -o build/mpcmaltool $(MPC_MAL_TOOL)

check-clang: build/domain.c
	$(CC) $(CLANG_FLAGS) $(SRC) build/domain.c
	$(CC) $(CLANG_FLAGS) $(FRONT_TOOL)
	$(CC) $(CLANG_FLAGS) $(CHECK_TOOL)
	$(CC) $(CLANG_FLAGS) $(SQUASH_TOOL)
	$(CC) $(CLANG_FLAGS) $(MPC_TOOL)
	$(CC) $(CLANG_FLAGS) $(ZK_TOOL)
	$(CC) $(CLANG_FLAGS) $(LIG_TOOL)
	$(CC) $(CLANG_FLAGS) -DZK_LIG $(LIG_ZK)
	$(CC) $(CLANG_FLAGS) $(MPC_MAL_TOOL)
	$(CC) $(CLANG_FLAGS) $(MCP_TOOL)
	$(CC) $(CLANG_FLAGS) $(TOKCOUNT)

# The client Wasm module (S7 U7, D152): the words source of the zktool client rows.
build/tfhe-client.wasm: build/checktool
	build/checktool --tfhe-client build/tfhe-client.wasm

# The Ligero kernel test module (S8 U1, D168): the words source of the wasm kernel rows of ligtool.
build/lig-kernel.wasm: build/checktool
	build/checktool --lig-kernel build/lig-kernel.wasm

# The node module (S8 U4, D311 step 2): the IR kernel block, the Ligero block and `memory`.
build/charter-node.wasm: build/checktool
	build/checktool --node build/charter-node.wasm

check: build/langc build/fronttool build/checktool build/zktool build/ligtool build/mcptool build/tokcount build/tfhe-client.wasm build/lig-kernel.wasm build/charter-node.wasm check-clang
	sh test/gate.sh
	sh test/review.sh
	build/fronttool
	build/checktool
	build/zktool
	build/ligtool

# The gadget rows of the Ligero back end (S7 L4, Q-CL-3, Q-CL-4): the rows mode, then the modes member, full,
# pke, split and keygen; a record only; check does not run it.
check-lig: build/ligzk build/tfhe-client.wasm
	build/ligzk
	build/ligzk member
	build/ligzk full
	build/ligzk pke
	build/ligzk split
	build/ligzk keygen
	build/ligzk cases
	build/ligzk client

# The Wasm verify of the S7 proofs (S8 U3, D274, D295): build/ligzk node SET; each proof of the set
# goes through the Wasm verify of build/lig-kernel.wasm and gives the lig_verify code (log k 14 at
# most; a larger proof is a skip row, Q-S8-11); classes: one
# refused proof for each verify_run class (7 to 13). A record only; check does not run it (Q-S8-7).
# Run it under the 4 GB guard (ruling 10-04).
check-node: build/ligzk build/lig-kernel.wasm build/tfhe-client.wasm
	build/ligzk node member
	build/ligzk node full
	build/ligzk node pke
	build/ligzk node split
	build/ligzk node keygen
	build/ligzk node classes
	build/ligzk node client

# The gopenksk fixture of the wasm kernel rows of ligtool (S8 U3, D295): the first accepted lig row of gopen
# (keys 0) writes test/lig-gopenksk.txt; a record only; check does not run it.
lig-fixture: build/ligzk
	build/ligzk fixture test/lig-gopenksk.txt

# The squash PBS rows (the 812 MB squash BSK, cc -O2): not in check (Q-S6-13).
check-squash: build/squashtool
	build/squashtool

# The MPC key set rows (the 5 parties make all the keys, cc -O2): not in check (Q-S6-17).
check-mpc: build/mpctool
	build/mpctool

# The S8b malicious-security MPC attack matrix + S7 Ligero ZK hooks (cc -O2): not in check (Q-S8b-7).
check-mpc-mal: build/mpcmaltool
	build/mpcmaltool

clean:
	rm -rf build
