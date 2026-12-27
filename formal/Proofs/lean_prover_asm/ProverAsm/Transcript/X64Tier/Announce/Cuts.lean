module

public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.ObserveExec
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# `announce_public` inlined into `cpu::prove_execution`: the cuts and what each walk must show

The fragment of `ProverAsm.Contract.Transcript.AnnounceSpec`, from directive 3004 of
`ProverX64V3Clmul.Prove.CpuProveExecution.code` (pinned assembly line 103323, where `ProverState::new` ends) to 3267
(line 103586, where `commit_keeping` starts): eight inlined `add_scalar`, each of the scalar `(n, 0, 0)` for a size `n`.
No call of `observe` or `add_scalar`.

Scalar `j` is ghost `20 + j`: `log_mem`, the six tables' rows, `log_inv_rate`. Its site has three cuts:

- `P` (`Site.i`): `n` scalars wait, a known word of the state, as is its tag, zero. The walk stores the scalar at lane
  `4 n`, then calls `do_reserve_and_handle` (fewer than 24 bytes free) or goes to `W`;
- `R` (`Site.iR`): `do_reserve_and_handle`'s return; the walk goes to `W`;
- `W` (`Site.iW`): region 1 the 24 bytes after the proof's (ghost 29), RSI the proof's length (ghost 28); the walk
  stores the scalar's bytes and the new length and goes to the next site (`Site.iN`).

Before scalar `4` four scalars wait: `dup` calls `duplex` first (3145), and the site starts at its return with none
waiting. Region 0 is the enclosing frame from the callees' return slot, 8 bytes below RSP, to 2888 above RSP: frame slot
`o(%rsp)` is offset `o + 8` (ghost 17 its base).
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The site of one scalar: its cuts' directives, the number of waiting scalars, the scalar's ghost, and what holds of
the registers and the frame's words at `P` (`regs`), `R` (`regsR`) and `W` (`regsW`), and through the site (`words`). -/
structure Site where
  i : Nat
  iR : Nat
  iW : Nat
  iN : Nat
  n : Nat
  val : Nat
  regs : List (Reg64 × Sym)
  regsR : List (Reg64 × Sym)
  regsW : List (Reg64 × Sym)
  regsN : List (Reg64 × Sym)
  words : List Write

/-- RSP in the frame region. -/
def rspR : Reg64 × Sym := (.rsp, .ptr 0 8)

/-- A cut at directive `i` with the frame region alone: registers, words, the callee's return directive. -/
def cutF (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) : Cut2 where
  i := i
  rs := [(17, 2896)]
  regs := rspR :: regs
  words := words
  ret := ret

/-- The state's tag, zero, and its count `n`, as known words. -/
def fsW (n : Nat) : List Write := [⟨0, 968, 8, .lit 0⟩, ⟨0, 1200, 8, .lit n⟩]

/-- **The store**, `n` scalars waiting. -/
def Site.P (s : Site) : Cut2 := cutF s.i s.regs (fsW s.n ++ s.words) s.iR

/-- **After `do_reserve_and_handle`.** -/
def Site.R (s : Site) : Cut2 := cutF s.iR s.regsR s.words 0

/-- **The append**: region 1 the 24 bytes after the proof's, RSI the proof's length. -/
def Site.W (s : Site) : Cut2 where
  i := s.iW
  rs := [(17, 2896), (29, 24)]
  regs := rspR :: (.rsi, .var 28) :: s.regsW
  words := s.words
  aliases := [(.bin .add .W64 (.load 0 1216 8) (.var 28), 1, 0)]

/-! ## What a walk's leaf must show -/

/-- The registers `qs` in the leaf `T`. -/
def regsIn (T : SState) (qs : List (Reg64 × Sym)) : Bool := qs.all fun q ↦ T.reg q.1 == some q.2

/-- The proof's free bytes, its capacity less its length. -/
abbrev freeS : Sym := .bin .sub .W64 (.load 0 1208 8) (.load 0 1224 8)

/-- **Fewer than 24 bytes free**: the condition of the call of `do_reserve_and_handle`. -/
abbrev fullC : SBool := (SBool.cmp .ult .W64 freeS (.lit 23)).or (SBool.cmp .eq .W64 freeS (.lit 23))

/-- The leaf stored the site's scalar at lane `4 n` of the state, its tag, and the count `n + 1`. -/
def storedIn (s : Site) (T : SState) : Bool :=
  (List.range 240).all fun j ↦ findWrite 0 (968 + j) T.mem ==
    NativeRustcProverX64.Transcript.Observe.stored (.lit (s.n + 1)) (.var s.val) (.lit 0) (.lit 0) s.n j

/-- What the store writes: the callees' return slot and the state. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 968, 1208)]

/-- **The call leaf of `P`'s walk**: the store, `do_reserve_and_handle(&proof.buf, len, 24)`, the registers of `R`
callee-saved and in place. -/
def Site.resOk (s : Site) (T : SState) : Bool :=
  storedIn s T && writesWithin T limP && T.reg .rsp == some (.ptr 0 0) && T.reg .rdi == some (.ptr 0 1208) &&
    T.reg .rsi == some (.load 0 1224 8) && T.reg .rdx == some (.lit 24) && regsIn T s.regsR &&
    s.regsR.all fun q ↦ calleeSaved q.1

/-- **The other leaf of `P`'s walk**, at `W`: the store, RSI the proof's length. -/
def Site.appOk (s : Site) (T : SState) : Bool :=
  storedIn s T && writesWithin T limP && regsIn T (rspR :: (.rsi, .load 0 1224 8) :: s.regsW)

/-- **The leaf of `R`'s walk**, at `W`: nothing written, RSI the proof's length. -/
def Site.retOk (s : Site) (T : SState) : Bool :=
  T.mem.isEmpty && regsIn T (rspR :: (.rsi, .load 0 1224 8) :: s.regsW)

/-- **The leaf of `W`'s walk**, at the next site: the scalar's three words after the proof's bytes, the new length. -/
def Site.pushOk (s : Site) (T : SState) : Bool :=
  writesWithin T [(0, 1224, 1232), (1, 0, 24)] && regsIn T (rspR :: s.regsN) &&
    ((List.range 8).all fun t ↦ findWrite 0 (1224 + t) T.mem == some (.bin .add .W64 (.lit 24) (.var 28), t)) &&
    ((List.range 8).all fun t ↦ findWrite 1 t T.mem == some (.var s.val, t)) &&
    ((List.range 16).all fun t ↦ findWrite 1 (8 + t) T.mem == some (.lit 0, t % 8))

/-- A value that no memory is read for: a scalar's ghost, a frame address, a literal. -/
def simple : Sym → Bool
  | .var j => decide (20 ≤ j) && decide (j ≤ 27)
  | .ptr r _ => r == 0
  | .lit _ => true
  | _ => false

/-- **A site's shape**: fewer than four scalars wait, its values are simple, its words are frame words between `8(%rsp)`
and `480(%rsp)`. -/
def Site.wf (s : Site) : Bool :=
  decide (s.n < 4) && simple (.var s.val) && s.regs.all (fun q ↦ simple q.2) && s.regsR.all (fun q ↦ simple q.2) &&
    s.regsW.all (fun q ↦ simple q.2) && s.regsN.all (fun q ↦ simple q.2) &&
    s.words.all fun w ↦ w.r == 0 && w.n == 8 && decide (16 ≤ w.off) && decide (w.off ≤ 480) && simple w.v

/-! ## The sites -/

/-- `leaq 992(%rsp), %r14`: the state's lanes, set at the second site. -/
def r14L : Reg64 × Sym := (.r14, .ptr 0 1000)

/-- The words of the frame the sites read: the last table's rows (`192`), `log_inv_rate` (`136`). -/
def w6 : Write := ⟨0, 200, 8, .var 26⟩

def w7 : Write := ⟨0, 144, 8, .var 27⟩

def r1 : List (Reg64 × Sym) := [(.rbx, .var 21), (.r13, .var 22), (.r12, .var 23), (.rbp, .var 24), (.r15, .var 25)]

def r2 : List (Reg64 × Sym) := [r14L, (.r13, .var 22), (.r12, .var 23), (.rbp, .var 24), (.r15, .var 25)]

def r3 : List (Reg64 × Sym) := [r14L, (.r12, .var 23), (.rbp, .var 24), (.r15, .var 25)]

def r4 : List (Reg64 × Sym) := [r14L, (.rbp, .var 24), (.r15, .var 25)]

def r5 : List (Reg64 × Sym) := [r14L, (.r15, .var 25)]

def r6 : List (Reg64 × Sym) := [r14L]

/-- RBP at the fragment's end: `2^61 - 1`, which `commit_keeping` compares lengths with. -/
def r8 : List (Reg64 × Sym) := [(.rbp, .lit 2305843009213693951)]

def s0 : Site :=
  { i := 3014, iR := 6935, iW := 3036, iN := 3043, n := 0, val := 20, regs := (.r14, .var 20) :: r1,
    regsR := (.r14, .var 20) :: r1, regsW := (.r14, .var 20) :: r1, regsN := r1, words := [w6, w7] }

def s1 : Site :=
  { i := 3043, iR := 6942, iW := 3068, iN := 3075, n := 1, val := 21, regs := r1,
    regsR := (.rbx, .var 21) :: r2, regsW := (.rbx, .var 21) :: r2, regsN := r2, words := [w6, w7] }

def s2 : Site :=
  { i := 3075, iR := 6949, iW := 3099, iN := 3106, n := 2, val := 22, regs := r2, regsR := r2, regsW := r2,
    regsN := r3, words := [w6, w7] }

def s3 : Site :=
  { i := 3106, iR := 6956, iW := 3130, iN := 3137, n := 3, val := 23, regs := r3, regsR := r3, regsW := r3,
    regsN := r4, words := [w6, w7] }

def s4 : Site :=
  { i := 3146, iR := 6963, iW := 3161, iN := 3168, n := 0, val := 24, regs := r4, regsR := r4, regsW := r4,
    regsN := r5, words := [w6, w7] }

def s5 : Site :=
  { i := 3168, iR := 6970, iW := 3192, iN := 3199, n := 1, val := 25, regs := r5, regsR := r5, regsW := r5,
    regsN := r6, words := [w6, w7] }

def s6 : Site :=
  { i := 3199, iR := 6977, iW := 3224, iN := 3231, n := 2, val := 26, regs := r6, regsR := r6,
    regsW := (.rcx, .var 26) :: r6, regsN := r6, words := [w6, w7] }

def s7 : Site :=
  { i := 3231, iR := 6985, iW := 3257, iN := 3265, n := 3, val := 27, regs := r6, regsR := [], regsW := r8,
    regsN := r8, words := [w7] }

/-- The fragment's jumps (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) :=
  [(3005, 6799), (3016, 3022), (3025, 6792), (3035, 6930), (6936, 3036), (3044, 6799), (3047, 3053), (3056, 6792),
    (3067, 6937), (6943, 3068), (3076, 6799), (3079, 3085), (3088, 6792), (3098, 6944), (6950, 3099), (3107, 6799),
    (3110, 3116), (3119, 6792), (3129, 6951), (6957, 3130), (3138, 6799), (3141, 3147), (3150, 6792), (3160, 6958),
    (6964, 3161), (3169, 6799), (3172, 3178), (3181, 6792), (3191, 6965), (6971, 3192), (3200, 6799), (3203, 3209),
    (3213, 6792), (3223, 6972), (6979, 3224), (3232, 6799), (3235, 3241), (3245, 6792), (3256, 6980), (6987, 3257)]

/-- The cuts' directives. -/
def cuts : List Nat :=
  [3014, 6935, 3036, 3043, 6942, 3068, 3075, 6949, 3099, 3106, 6956, 3130, 3137, 3146, 6963, 3161, 3168, 6970, 3192,
    3199, 6977, 3224, 3231, 6985, 3257, 3265, 3267]

/-- **The start**: the eight sizes in the frame, the state new. -/
def c0 : Cut2 := cutF 3004 []
  (fsW 0 ++ [⟨0, 2112, 8, .var 20⟩, ⟨0, 2064, 8, .var 21⟩, ⟨0, 2072, 8, .var 22⟩, ⟨0, 2080, 8, .var 23⟩,
    ⟨0, 2088, 8, .var 24⟩, ⟨0, 2096, 8, .var 25⟩, ⟨0, 2104, 8, .var 26⟩, w7]) 0

/-- **Before the fifth scalar**: four wait. `duplex` returns to 3146. -/
def c4 : Cut2 := cutF 3137 r4 (fsW 4 ++ [w6, w7]) 3146

/-- **After the last append**: two words of the frame are set for `commit_keeping`. -/
def c8 : Cut2 := cutF 3265 r8 [] 0

end

end ProverAsm.Transcript.X64Tier.Announce
