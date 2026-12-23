module

public import ProverAsm.Bus.X64.Products.RL.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `RL`'s scalar message (part b, directives 6371–7073)

A round's message when the trees are small (`fold_and_message_scalar`, inlined): for each tree `k`
(`.LBB384_732`, 6371; R15 `k`, R14 the slot of its state's address at `648 + 8 k`) the new values'
block (`__rust_alloc` of `96 ⌈n / 8⌉`, `8` dangling when empty), the identity's runs halved twice
(two inlined `coarsen`s by two: a loop to the first kept run, `malloc(64)`, a loop pushing onto the
`Vec`s at 2128 and 1344, through `__rust_realloc`/`__rust_alloc` when full), the job (`992`: the
halves at 2448, the values' count at 2616, the runs, the state, the challenge's copy at 1680, the
runs' second `Vec`, the `SplitEq` at 1728, the block at 2936), then `map_reduce` of the fold and
message closure: serial below `2048` groups (`.LBB384_775`), else the slots (`posix_memalign`),
`IN_TASK`, the `Pool`'s dispatch in `Q`'s shape (`Q.Disp.cs`: lock, publication, the sleepers
woken, `drain`, the workers awaited, the result's mutex, its payload), the slots' reduction. Then
the old values and runs freed, the new ones in the state, the message at `672 + 96 k`; after the
third tree `.LBB384_884` (7336) on to part f's `.LBB384_1001` (8474).

Every cut is `RL.cutL`'s; while `IN_TASK` is set (region 24, `cut3`'s byte) `RL.cutD`'s, and after
`POOL`'s load `RL.cutP`'s (the `Pool` own region 1, born at 6794). A
loop's element is a fresh own region aliased at its address; it and a pushed slot are born (bytes of
a block the function allocated).

Ghosts 1100 to 1199 and 1700 to 1729 (the trees' states' words): 1101 to 1103 the challenge;
1110 the groups `⌈n / 8⌉`; 1111 the new block; 1112 to 1125 a `coarsen`'s loop; 1126 to 1131 the two runs' `Vec`s; 1132 the chunks; 1133 to 1144 the message's
accumulators; 1145 the serial window; 1146 to 1157 a window's message; 1158 to 1167 the slots;
1168 to 1181 the slots' reduction; 1182 to 1191 the dispatch.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace RL.B

open R BIN

/-! ### The tree's turn -/

/-- The slot of tree `k`'s state's address. -/
def sl (k : Nat) : Sym := .ptr 8 (648 + 8 * k)

/-- The three slots of the trees' states' addresses (648). -/
def wSl : List Write := (List.range 3).map fun t => ⟨8, 648 + 8 * t, 8, tp t⟩

/-- The trees' states from `k` on (`RL.wTrees`) and the challenge (2256). -/
def wSt (k : Nat) : List Write :=
  wTrees k ++ [⟨8, 2256, 8, v 1101⟩, ⟨8, 2264, 8, v 1102⟩, ⟨8, 2272, 8, v 1103⟩]

/-- The turn's words: the `SplitEq`, the states' slots, the trees' states from `k` on. -/
def wH (k : Nat) : List Write := wSE ++ wSl ++ wSt k

/-- **The tree's turn** (`.LBB384_732`, 6371). -/
def hd (k : Nat) : Cut2 := cutL 6371 [(.r14, sl k), (.r15, .lit k)] (wH k)

/-- The groups, `⌈n / 8⌉` (1110). -/
def nq : Sym := v 1110

/-- From the block on: `k` at 56, the challenge's copy at 1680, the groups at 2616. -/
def wM (k : Nat) : List Write :=
  wH k ++ [⟨8, 56, 8, .lit k⟩, ⟨8, 1680, 8, v 1101⟩, ⟨8, 1688, 8, v 1102⟩, ⟨8, 1696, 8, v 1103⟩,
    ⟨8, 2616, 8, nq⟩]

/-- The turn's registers through the block: RBX the groups, R12 the state, R14 the slot. -/
def rM (k : Nat) : List (Reg64 × Sym) := [(.rbx, nq), (.r12, tp k), (.r14, sl k)]

/-- After `__rust_alloc` of the block: RAX it (1111). -/
def ba (k : Nat) : Cut2 := cutL 6394 ((.rax, v 1111) :: rM k) (wM k ++ [⟨8, 128, 8, .lit 8⟩])

/-- The block (or the dangling `8`), `.LBB384_735`. -/
def bj (k : Nat) : Cut2 := cutL 6399 ((.rax, v 1111) :: rM k) (wM k)

/-- From the runs' loops on: the block at 40, the next slot at 1440, the groups at 384, `4 ·` them
at 336, the runs' address at 464, the state at 48. -/
def wN (k : Nat) : List Write :=
  wM k ++ [⟨8, 40, 8, v 1111⟩, ⟨8, 1440, 8, sl (k + 1)⟩, ⟨8, 384, 8, nq⟩,
    ⟨8, 336, 8, .bin .mul .W64 nq (.lit 4)⟩, ⟨8, 464, 8, .ptr 8 (tb k + 72)⟩, ⟨8, 48, 8, tp k⟩]

/-- The first runs' `Vec` (2128: capacity 1126, pointer 1127, length 1128). -/
def wV1 : List Write := [⟨8, 2128, 8, v 1126⟩, ⟨8, 2136, 8, v 1127⟩, ⟨8, 2144, 8, v 1128⟩]

/-- One inlined `coarsen` by two: the first loop's head `h1` (`bl`, `rn`, `en` the bytes left, the
run, the end) and body; the kept run before `malloc(64)` (`mc`: `lo`, `hi` the run, `nx` the next,
`en` the end), after it (`pm`: RAX the block); the block (`pm + 2`); the second loop's head `h2`
(R15 the run, RAX the `Vec`'s pointer, `len` its length, RSI its capacity, RDX the end) and body;
the run to push into a full `Vec` (`pu`); the growth by `__rust_alloc` (`ga0`, RCX
the new size) and after it or `__rust_realloc` (`gb`, `ga`: RAX the new pointer, R15 the new
capacity; RDI, which the call clobbers, saved at 96); the push (`st`: `plo`, `phi` the run, `pnx`
the next); the join (`jn`: RAX, RSI, `len`). -/
structure Co where
  h1 : Nat
  pm : Nat
  h2 : Nat
  ga : Nat
  ga0 : Nat
  gb : Nat
  st : Nat
  jn : Nat
  mc : Nat
  pu : Nat
  bl : Reg64
  rn : Reg64
  en : Reg64
  lo : Reg64
  hi : Reg64
  nx : Reg64
  plo : Reg64
  phi : Reg64
  pnx : Reg64
  len : Reg64
  words : List Write

/-- The `Vec` being built and the end (1120 to 1122, 1114). -/
def Co.vec (c : Co) : List (Reg64 × Sym) := [(.rax, v 1120), (c.len, v 1121), (.rsi, v 1122), (.rdx, v 1114)]

/-- The end saved at 128. -/
def w128 : List Write := [⟨8, 128, 8, v 1114⟩]

def Co.h1C (c : Co) : Cut2 := cutL c.h1 [(c.bl, v 1112), (c.rn, v 1113), (c.en, v 1114)] c.words

def Co.b1C (c : Co) : Cut2 :=
  cutL (c.h1 + 3) [(c.bl, v 1112), (c.rn, .ptr (own 1) 0), (c.en, v 1114)] c.words [(1113, 16)]
    (ro := [own 1]) (born := [own 1])

/-- The kept run, before `malloc(64)`: the walks from here on hold no run of the runs' block. -/
def Co.mcC (c : Co) : Cut2 :=
  cutL c.mc [(c.lo, v 1116), (c.hi, v 1117), (c.nx, v 1118), (c.en, v 1114)] c.words

def Co.pmC (c : Co) : Cut2 :=
  cutL c.pm [(.rax, v 1115), (c.lo, v 1116), (c.hi, v 1117), (c.nx, v 1118)] (c.words ++ w128)

def Co.bkC (c : Co) : Cut2 :=
  cutL (c.pm + 2) [(.rax, .ptr (own 1) 0), (c.lo, v 1116), (c.hi, v 1117), (c.nx, v 1118)] (c.words ++ w128)
    [(1115, 64)] (born := [own 1])

def Co.h2C (c : Co) : Cut2 := cutL c.h2 ((.r15, v 1119) :: c.vec) (c.words ++ w128)

def Co.b2C (c : Co) : Cut2 :=
  cutL (c.h2 + 3) ((.r15, .ptr (own 1) 0) :: c.vec) (c.words ++ w128) [(1119, 16)] (ro := [own 1])
    (born := [own 1])

/-- The run to push and the next, and the length. -/
def Co.pR (c : Co) : List (Reg64 × Sym) := [(c.plo, v 1116), (c.phi, v 1117), (c.pnx, v 1118), (c.len, v 1121)]

/-- The run to push into a full `Vec` (its length its capacity), before the growth. -/
def Co.puC (c : Co) : Cut2 := cutL c.pu (c.vec ++ c.pR) (c.words ++ w128)

/-- The new size. -/
def nsz : Sym := .bin .shl .W64 (v 1124) (.lit 4)

/-- In the growth: `r` the new pointer or size, the old pointer at 224, capacity at 160, the new
size at 304, RDI at 96. -/
def Co.grC (c : Co) (i : Nat) (r : Reg64 × Sym := (.rax, v 1123)) : Cut2 :=
  cutL i (r :: (.r15, v 1124) :: (c.pR.filter (·.1 != .rdi)))
    (c.words ++ w128 ++ [⟨8, 224, 8, v 1120⟩, ⟨8, 160, 8, v 1122⟩, ⟨8, 304, 8, nsz⟩,
      ⟨8, 96, 8, ((c.pR.find? (·.1 == .rdi)).map (·.2)).getD (.lit 0)⟩])

def Co.stC (c : Co) : Cut2 :=
  cutL c.st (c.vec ++ c.pR) (c.words ++ w128) [(1125, 16)]
    [(.bin .add .W64 (v 1120) (.bin .shl .W64 (v 1121) (.lit 4)), own 1, 0)] (born := [own 1])

/-- The join: the `Vec` (capacity `cap`, pointer `ptr`, length `ln`). -/
def Co.jnC (c : Co) (cap ptr ln : Nat) : Cut2 := cutL c.jn [(.rax, v ptr), (.rsi, v cap), (c.len, v ln)] c.words

/-- The first `coarsen` (`.LBB384_736` to `.LBB384_751`), over the state's runs. -/
def co1 (k : Nat) : Co :=
  ⟨6413, 6431, 6438, 6475, 6476, 6480, 6486, 6498, 6427, 6453, .rax, .rcx, .rdx, .rbx, .r14, .r15, .r12, .rbx,
    .rdi, .r14, wN k⟩

/-- The second (`.LBB384_752` to `.LBB384_767`), over the first's runs. -/
def co2 (k : Nat) : Co :=
  ⟨6504, 6522, 6529, 6566, 6567, 6571, 6577, 6589, 6518, 6544, .r14, .rax, .rcx, .rbx, .r12, .r15, .r14, .rbx,
    .r12, .rdi, wN k ++ wV1⟩

def Co.cuts (c : Co) (cap ptr ln : Nat) : List Cut2 :=
  [c.h1C, c.b1C, c.mcC, c.pmC, c.bkC, c.h2C, c.b2C, c.puC, c.grC c.ga, c.grC c.ga0 (.rcx, nsz), c.grC c.gb,
    c.stC, c.jnC cap ptr ln]

/-! ### The job and `map_reduce` -/

/-- The halves, `nq - nq / 2`. -/
def hq : Sym := .bin .sub .W64 nq (.bin .shr .W64 nq (.lit 1))

/-- The chunks (1132). -/
def nch : Sym := v 1132

/-- The job's words: the second runs' `Vec` (1344: 1129 to 1131), the block at 2936, the halves at
2448, the closure's environment at 992. -/
def wJ (k : Nat) : List Write :=
  wN k ++ wV1 ++ [⟨8, 1344, 8, v 1129⟩, ⟨8, 1352, 8, v 1130⟩, ⟨8, 1360, 8, v 1131⟩, ⟨8, 2936, 8, v 1111⟩,
    ⟨8, 2448, 8, hq⟩, ⟨8, 992, 8, .ptr 8 2448⟩, ⟨8, 1000, 8, .ptr 8 2616⟩, ⟨8, 1008, 8, .ptr 8 2128⟩,
    ⟨8, 1016, 8, tp k⟩, ⟨8, 1024, 8, .ptr 8 1680⟩, ⟨8, 1032, 8, .ptr 8 1344⟩, ⟨8, 1040, 8, .ptr 8 1728⟩,
    ⟨8, 1048, 8, .ptr 8 2936⟩]

/-- The message's twelve words at 128, 160 and 224 (ghosts from `g`). -/
def wMsg (g : Nat) : List Write :=
  (List.range 4).map (fun j => ⟨8, 128 + 8 * j, 8, v (g + j)⟩) ++
    (List.range 4).map (fun j => ⟨8, 160 + 8 * j, 8, v (g + 4 + j)⟩) ++
    (List.range 4).map (fun j => ⟨8, 224 + 8 * j, 8, v (g + 8 + j)⟩)

/-- The serial path's words: the environment's copy at 1216, the message so far (1133 to 1144). -/
def wS (k : Nat) : List Write :=
  wJ k ++ [⟨8, 1216, 8, .ptr 8 2448⟩, ⟨8, 1224, 8, .ptr 8 2616⟩, ⟨8, 1232, 8, .ptr 8 2128⟩,
    ⟨8, 1240, 8, tp k⟩, ⟨8, 1248, 8, .ptr 8 1680⟩, ⟨8, 1256, 8, .ptr 8 1344⟩, ⟨8, 1264, 8, .ptr 8 1728⟩,
    ⟨8, 1272, 8, .ptr 8 2936⟩] ++ wMsg 1133

/-- The serial windows (`.LBB384_775`, 6686): RBX the window (1145), R12 the chunks, R14 the block,
R15 `k`. -/
def sw (k : Nat) : Cut2 := cutL 6686 [(.rbx, v 1145), (.r12, nch), (.r14, v 1111), (.r15, .lit k)] (wS k)

/-- After a window: its message at 1472 (1146 to 1157). -/
def swr (k : Nat) : Cut2 :=
  cutL 6692 [(.rbx, v 1145), (.r12, nch), (.r14, v 1111), (.r15, .lit k)]
    (wS k ++ (List.range 12).map fun j => ⟨8, 1472 + 8 * j, 8, v (1146 + j)⟩)

/-- The serial path (`.LBB384_773`, 6662): RAX the groups. -/
def sv (k : Nat) : Cut2 := cutL 6662 [(.rax, nq), (.r12, nch), (.r14, v 1111), (.r15, .lit k)] (wJ k)

/-- The parallel path's words: the job's address at 1416, the flag's at 1424. -/
def wQ (k : Nat) : List Write := wJ k ++ [⟨8, 1416, 8, .ptr 8 992⟩, ⟨8, 1424, 8, .ptr 8 95⟩]

/-- After `TOPOLOGY`'s initialization (7107), and with it ready (`.LBB384_769`, 6632): R12 the
chunks. -/
def ti (k i : Nat) : Cut2 := cutL i [(.r12, nch)] (wQ k)

/-- `TOPOLOGY`'s counts (1159, 1160) and the threads, their sum. -/
def c1 : Sym := v 1159
def c2 : Sym := v 1160
def thr : Sym := .bin .add .W64 c2 c1

/-- From the slots on: the first count at 160, the threads at 128. -/
def wT (k : Nat) : List Write := wQ k ++ [⟨8, 160, 8, c1⟩, ⟨8, 128, 8, thr⟩]

/-- After the slots' `posix_memalign` (6658): EAX its status (1161), the block (1158) at 1472, R15
their bytes. -/
def pa (k : Nat) : Cut2 :=
  cutL 6658 [(.rax, v 1161), (.rbx, c2), (.r12, nch), (.r15, .bin .shl .W64 thr (.lit 7))]
    (wT k ++ [⟨8, 1472, 8, v 1158⟩])

/-- The slots' words: the block at 96, its slots at 304 (1193: the threads, `0` without a block). -/
def wZ (k : Nat) : List Write := wT k ++ [⟨8, 96, 8, v 1158⟩, ⟨8, 304, 8, v 1193⟩]

/-- The slots' registers: RBX the second count, R12 the chunks, R15 the threads. -/
def rZ : List (Reg64 × Sym) := [(.rbx, c2), (.r12, nch), (.r15, thr)]

/-- Four tags at once (`.LBB384_785`, 6744): RSI the fourth slot's (own region 1, born, four
slots), RCX the slots done (1162), RDX the slots to do so (1163), RAX the slots left over (1164). -/
def z4 (k : Nat) : Cut2 :=
  cutL 6744 (rZ ++ [(.rsi, .ptr (own 1) 384), (.rcx, v 1162), (.rdx, v 1163), (.rax, v 1164)]) (wZ k)
    [(1165, 512)] (born := [own 1])

/-- One tag (`.LBB384_788`, 6760): at RCX plus RDX (own region 1, born), RAX the end. -/
def z1 (k : Nat) : Cut2 :=
  cutL 6760 (rZ ++ [(.rcx, v 1166), (.rdx, v 1167), (.rax, v 1164)]) (wZ k) [(1165, 8)]
    [(.bin .add .W64 (v 1166) (v 1167), own 1, 0)] (born := [own 1])

/-- The tags cleared (`.LBB384_789`, 6765), `IN_TASK` not yet set. -/
def zj (k : Nat) : Cut2 := cutD 6765 rZ (wZ k) (task := .lit 0)

/-- The job published: the slots' view at 1472 (the block, `1`, the threads), the job at 2312. -/
def wP0 (k : Nat) : List Write :=
  wZ k ++ [⟨8, 1472, 8, v 1158⟩, ⟨8, 1480, 8, .lit 1⟩, ⟨8, 1488, 8, thr⟩, ⟨8, 2312, 8, .ptr 8 1472⟩,
    ⟨8, 2320, 8, .ptr 8 1416⟩]

/-- The job published (`IN_TASK` set: `RL.cutD`'s byte). -/
def wP (k : Nat) : List Write := wP0 k

/-- R15 the `Pool`, R14 its mutex. -/
def rPl : List (Reg64 × Sym) := [(.r15, pool), (.r14, m536)]

/-- From the lock on: the second count at 512, the poison flag at 224 (1182). (The mutex's address
at 352 is never read back.) -/
def wL (k : Nat) : List Write := wP k ++ [⟨8, 512, 8, c2⟩, ⟨8, 224, 4, v 1182⟩]

/-- With the payload's second word (1191) saved at 352. -/
def wL' (k : Nat) : List Write := wL k ++ [⟨8, 352, 8, v 1191⟩]

/-- The dispatch's cuts after `IN_TASK` is set: after `TOPOLOGY`'s (7111) and `POOL`'s (7115)
initializations, `TOPOLOGY` ready (`.LBB384_791`, 6781), the inline path (`.LBB384_814`, 6895);
after `POOL`'s load (6794, the `Pool` new); after the lock (6798, or its `lock_contended`, 7120),
the panic count's fast or slow path (`.LBB384_796`, 6802; 7127); `drain`'s call (`.LBB384_799`,
6826); the sleepers' loop (`.LBB384_833`, 7084: RBX the
end (1183), R14 the sleepers (1184), R12 the offset (1185); the sleeper (own region 2, read-only,
24 bytes from `R14 + R12 + 24`) and its thread (own region 3)) and after a wake (7103); after
`drain` (6830); the workers' count's `cmpxchg` loop (6833: RAX 1188) and the wait (6843: RAX
1189); the result's mutex (`.LBB384_804`, 6848; RDX its address after the lock, 6855, `.LBB384_806`,
6859) and after its `lock_contended` (7137) and slow path (7145); with the payload (R12 1190, its
second word 1191 in RSI: `.LBB384_809` 6874, `.LBB384_811` 6881, `.LBB384_812` 6886), after the
wakes and slow paths (7159, 7179, 7188, 7171: RSI saved at 352, or in R15); after
`drain_into_slots` and at the join (`.LBB384_815`, 6901). -/
def dCs (k : Nat) : List Cut2 :=
  [cutD 7111 rZ (wP k), cutD 7115 rZ (wP k), cutD 6781 rZ (wP k), cutD 6895 rZ (wP k),
    cutP 6794 ([(.rbx, c2), (.r12, nch)] ++ rPl) (wP k),
    cutP 6798 ([(.rbx, c2), (.r12, nch)] ++ rPl) (wP k),
    cutP 6802 ([(.rbx, c2), (.r12, nch)] ++ rPl) (wP k),
    cutP 6826 [(.r15, pool)] (wL k),
    cutP 6848 [(.rbx, c2), (.r15, pool)] (wL k),
    cutP 6855 ([(.rbx, c2), (.rdx, m544)] ++ rPl) (wL k),
    cutP 6859 ([(.rbx, c2), (.rdx, m544)] ++ rPl) (wL k),
    cutP 6874 ([(.rbx, c2), (.r12, v 1190), (.rsi, v 1191), (.rdx, m544)] ++ rPl) (wL k),
    cutP 6881 ([(.rbx, c2), (.r12, v 1190), (.rsi, v 1191)] ++ rPl) (wL k),
    cutP 6886 ([(.rbx, c2), (.r12, v 1190), (.rsi, v 1191)] ++ rPl) (wL k),
    cutP 7120 ([(.rbx, c2), (.r12, nch)] ++ rPl) (wP k),
    cutP 7127 ([(.rbx, c2), (.r12, nch)] ++ rPl) (wP k),
    cutP 7084 ([(.rbx, v 1183), (.r14, v 1184), (.r12, v 1185), (.r15, pool)]) (wL k) [(1186, 24), (1187, 48)]
      [(.bin .add .W64 (v 1184) (v 1185), own 2, -24), (.load (own 2) 0 8, own 3, 0)] [own 2],
    cutP 7103 ([(.rbx, v 1183), (.r14, v 1184), (.r12, v 1185), (.r15, pool)]) (wL k),
    cutP 6830 [(.r15, pool)] (wL k),
    cutP 6833 [(.rax, v 1188), (.rdx, .lit 9223372036854775808), (.rbx, c2), (.r15, pool)] (wL k),
    cutP 6843 [(.rax, v 1189), (.rbx, c2), (.r15, pool)] (wL k),
    cutP 7137 ([(.rbx, c2), (.r12, m544)] ++ rPl) (wL k),
    cutP 7145 ([(.rbx, c2), (.r12, m544)] ++ rPl) (wL k),
    cutP 7159 ([(.rbx, c2), (.r12, v 1190)] ++ rPl) (wL' k),
    cutP 7179 ([(.rbx, c2), (.r12, v 1190)] ++ rPl) (wL' k),
    cutP 7188 ([(.rbx, c2), (.r12, v 1190)] ++ rPl) (wL' k),
    cutP 7171 [(.rbx, c2), (.r12, v 1190), (.r14, m536), (.r15, v 1191)] (wL k),
    cutD 6901 [(.rbx, c2), (.r15, thr)] (wP k)]

/-- After `IN_TASK` is cleared. -/
def wC (k : Nat) : List Write := wP0 k

/-- The slots' reduction (`.LBB384_818`, 6928): R14 the offset (1168), RCX the end (1169), the
accumulators in RBX, R10, RDI, R11, R9, RDX, R8, R15, RSI, R12 and at 160, 224 (1170 to 1181); the
slot (own region 1, read-only, 104 bytes at the block plus the offset); `IN_TASK` cleared. -/
def red (k : Nat) : Cut2 :=
  cutL 6928 [(.r14, v 1168), (.rcx, v 1169), (.rbx, v 1170), (.r10, v 1171), (.rdi, v 1172),
      (.r11, v 1173), (.r9, v 1174), (.rdx, v 1175), (.r8, v 1176), (.r15, v 1177), (.rsi, v 1178),
      (.r12, v 1179)]
    ((wC k).filter (fun w => !(w.r == 8 && (w.off == 160 || w.off == 224))) ++
      [⟨8, 160, 8, v 1180⟩, ⟨8, 224, 8, v 1181⟩])
    [(1192, 104)] [(.bin .add .W64 (v 1158) (v 1168), own 1, 0)] [own 1]

/-- The message's words in place of the scratch at 128, 160, 224. -/
def wE (ws : List Write) : List Write :=
  ws.filter (fun w => !(w.r == 8 && (w.off == 128 || w.off == 160 || w.off == 224))) ++ wMsg 1133

/-- After the slots' `free` (7025). -/
def sf (k : Nat) : Cut2 := cutL 7025 [] (wE (wC k))

/-- After the values' `free` (`.LBB384_826`, 7035): RBX the state, R14 the block, R15 `k`. -/
def vf (k : Nat) : Cut2 := cutL 7035 [(.rbx, tp k), (.r14, v 1111), (.r15, .lit k)] (wE (wJ k))

/-- After the runs' `free` (`.LBB384_828`, 7050): the first runs' `Vec` copied to 1472. -/
def rf (k : Nat) : Cut2 :=
  cutL 7050 [(.rbx, tp k), (.r15, .lit k)]
    (wE (wJ k) ++ [⟨8, 1472, 8, v 1126⟩, ⟨8, 1480, 8, v 1127⟩, ⟨8, 1488, 8, v 1128⟩])

/-- After the second runs' `free` (`.LBB384_830`, 7062): R14 the next tree's slot. -/
def mf (k : Nat) : Cut2 := cutL 7062 [(.r14, sl (k + 1)), (.r15, .lit k)] (wE (wJ k))

/-- The return directive of the call a cut's walk makes (`Cut.ret`; one per walk). -/
def rets : List (Nat × Nat) :=
  [(6371, 6394), (6427, 6431), (6453, 6475), (6476, 6480), (6518, 6522), (6544, 6566), (6567, 6571),
    (6589, 7107), (6662, 7035), (6686, 6692), (6692, 7035), (6632, 6658), (6765, 7111), (6781, 7115),
    (6895, 6901), (6794, 7120), (6798, 7127), (6802, 6830), (7120, 7127), (7127, 6830), (7084, 7103),
    (6826, 6830), (6848, 7137), (6855, 7145), (6859, 7179), (7137, 7145), (7145, 7179), (6874, 7159),
    (6881, 7188), (6886, 7171), (6901, 7025), (6928, 7025), (7025, 7035), (7035, 7050), (7050, 7062)]

/-- Tree `k`'s cuts, each with its walk's return directive. -/
def turn (k : Nat) : List Cut2 :=
  ([hd k, ba k, bj k] ++ (co1 k).cuts 1126 1127 1128 ++ (co2 k).cuts 1129 1130 1131 ++
    [sv k, sw k, swr k, ti k 7107, ti k 6632, pa k, z4 k, z1 k, zj k] ++ dCs k ++
    [red k, sf k, vf k, rf k, mf k]).map fun c => { c with ret := (rets.lookup c.i).getD 0 }

/-- Tree `k`'s cut at directive `i`. -/
def cutAt (k i : Nat) : Cut2 := ((turn k).find? (·.i == i)).getD (hd k)

/-- The panics part b reaches, stops of its walks: calls of stop entries (`Products.panicSites`),
the blocks' heads when they touch no memory (`.LBB384_1065`, 1120, 1127, 1151, 1153, 1156, 1157),
else the calls themselves (`handle_error` at 8879 and 8889, after the `coarsen`s' capacity
overflows `.LBB384_1074`/`1076` and `.LBB384_1154`/`1155`, which store through the word at 1712, and
at 8896; `unwrap_failed` at 9151 and 9169). -/
def panics : List Nat := [8829, 8879, 8889, 8896, 9118, 9151, 9153, 9169, 9282, 9292, 9309, 9312]

/-- The cut after tree `k`: the next tree's turn, or part f's `.LBB384_1001` (8474) after the third. -/
def next (k : Nat) : Cut2 := if k < 2 then cutAt (k + 1) 6371 else cutF 8474

/-- The cuts tree `k`'s walks end at: its own but its turn, and `next k`. -/
def tgts (k : Nat) : List Cut2 := (turn k).tail ++ [next k]

/-- Tree `k`'s walks' stops: its cuts, the next one, the panics. -/
def stops (k : Nat) : List Nat := ((turn k).map (fun c : Cut2 => c.i) ++ [8474] ++ panics).dedup

end RL.B

end

end ProverAsm.Bus.X64.Products
