module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Inner.ReadEnd
import all ProverAsm.Runtime.X64.Topology.Inner.ReadWalks

/-!
# `fs::read_to_string`: the reads

std's `default_read_to_end`, inlined. `Lp` is the state at the head of a round (`216`, or `226` for one more probe): the
`Vec` has `N` of `C` bytes at `P`. A round grows the `Vec` if fewer than 32 bytes are free (`at245`), then reads into
the free bytes (`Rd`, `reads`). A read that fails with `EINTR` is repeated: `ask_loop`: one that fails so for ever is an end of the setup. Each other
round makes the `Vec` longer, of fewer than `2 ^ 63` bytes, so the rounds end (`rounds`). Nothing is assumed of
the file.

RCX is the end of the bytes that std knows to be initialized. It is at most the capacity (`Ini`): a growth and a probe
set it to the length, and a read makes it no larger. So the bounds check of the slice up to it never fails.
-/

namespace ProverAsm.Runtime.Topo.Inner.ReadFs

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.ReadToStringInner (code jumpTargets)
open ProverAsm.Runtime.Topo.Read (osf la OwnSame)

@[expose] public section

/-- The frame's words in the loop: the `Vec`, and the size `M` of the next read. -/
abbrev exL (P C N M : BitVec 64) : List (Nat × BitVec 64) := [(488, C), (496, P), (504, N), (472, M)]

/-- And the result's address `A`, while R13 holds a size. -/
abbrev exQ (P C N M A : BitVec 64) : List (Nat × BitVec 64) := [(488, C), (496, P), (504, N), (472, M), (456, A)]

/-- And the end `X` of the initialized bytes, around a read. -/
abbrev exR (P C N M A X : BitVec 64) : List (Nat × BitVec 64) := (448, X) :: exQ P C N M A

/-- **The initialized bytes end in the `Vec`'s block.** -/
def Ini (C : BitVec 64) (m : MachineData) : Prop := (reg m .rcx).toNat ≤ C.toNat

/-- **The head of a round.** -/
structure Lp [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) (d : Nat)
    (σ : RtState) (P C N M : BitVec 64) (m : MachineData) : Prop where
  st : St rt S 560 σ0 [] R (hd m0) m0 d σ (bufBlk P C.toNat) (exL P C N M) [] m
  le : N.toNat ≤ C.toNat
  hM : M ≠ 0#64
  r13 : reg m .r13 = reg m0 .rdi
  rbx : reg m .rbx = C
  r14 : reg m .r14 = N

/-- **While the code bounds the size** of the next read: R13 is at most the free bytes. -/
structure Rq [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) (d : Nat)
    (σ : RtState) (P C N M : BitVec 64) (m : MachineData) : Prop where
  st : St rt S 560 σ0 [] R (hd m0) m0 d σ (bufBlk P C.toNat) (exQ P C N M (reg m0 .rdi)) [] m
  hM : M ≠ 0#64
  rbx : reg m .rbx = C
  r14 : reg m .r14 = N
  pos : 0 < (reg m .r13).toNat
  room : N.toNat + (reg m .r13).toNat ≤ C.toNat
  ini : Ini C m

/-- **Before a read** of R13 bytes to the free ones. -/
structure Rd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) (d : Nat)
    (σ : RtState) (P C N M X : BitVec 64) (m : MachineData) : Prop where
  st : St rt S 560 σ0 [] R (hd m0) m0 d σ (bufBlk P C.toNat) (exR P C N M (reg m0 .rdi) X) [] m
  hM : M ≠ 0#64
  rbx : reg m .rbx = C
  r14 : reg m .r14 = N
  pos : 0 < (reg m .r13).toNat
  room : N.toNat + (reg m .r13).toNat ≤ C.toNat
  ini : X.toNat ≤ C.toNat

/-- **The rounds that make the `Vec` longer** than `n` bytes reach the function's end. -/
def More [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) (n : Nat) : Prop :=
  ∀ σ P C N M (st : MachineState), n < N.toNat → Lp rt S σ0 R m0 8 σ P C N M st.data →
    (st.pc = Host.addrOf (k + 216) ∧ Ini C st.data ∨ st.pc = Host.addrOf (k + 226)) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st

end

public section

section
variable [Host] {rt : Runtime} {S k d n : Nat} {s : Stk} {σ0 σ σ' : RtState} {tb e : BitVec 64}
  {R : List Blk} {m0 m m1 : MachineData} {P C N M X : BitVec 64} {st : MachineState}

omit [Host] in
theorem Ini.of_reg (h : Ini C m) (h' : reg m1 .rcx = reg m .rcx) : Ini C m1 := by
  unfold Ini
  rw [h']
  exact h

/-- **A leaf that keeps the head's words and registers.** -/
theorem Lp.leaf (h : Lp rt S σ0 R m0 8 σ P C N M m) {Xs Rs : List Blk} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (hf : Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat) (exL P C N M) []
      (wenv 560 m0 (hdr (hd m0) ++ Xs) Rs m ret) k lim m lf st) (h1 : lf.S.reg .rsp = some (.ptr 0 (d : Int)))
    (h2 : lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int))) (h3 : keepsAll [.r13, .rbx, .r14] lf.S = true) :
    Lp rt S σ0 R m0 d σ P C N M st.data := by
  have hk : ∀ r ∈ [Reg64.r13, .rbx, .r14], reg st.data r = reg m r := fun r hr ↦
    hf.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h3 r hr))
  exact ⟨hf.state d h1 h2, h.le, h.hM, (hk _ (by simp)).trans h.r13, (hk _ (by simp)).trans h.rbx,
    (hk _ (by simp)).trans h.r14⟩

theorem Rd.leaf (h : Rd rt S σ0 R m0 8 σ P C N M X m) {Xs Rs : List Blk} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (hf : Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat) (exR P C N M (reg m0 .rdi) X) []
      (wenv 560 m0 (hdr (hd m0) ++ Xs) Rs m ret) k lim m lf st) (h1 : lf.S.reg .rsp = some (.ptr 0 (d : Int)))
    (h2 : lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int))) (h3 : keepsAll [.r13, .rbx, .r14] lf.S = true) :
    Rd rt S σ0 R m0 d σ P C N M X st.data := by
  have hk : ∀ r ∈ [Reg64.r13, .rbx, .r14], reg st.data r = reg m r := fun r hr ↦
    hf.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h3 r hr))
  have h13 := hk .r13 (by simp)
  exact ⟨hf.state d h1 h2, h.hM, (hk _ (by simp)).trans h.rbx, (hk _ (by simp)).trans h.r14, by rw [h13]; exact h.pos,
    by rw [h13]; exact h.room, h.ini⟩

/-- A call that keeps the callee-saved registers. -/
theorem Rd.back {d' : Nat} (h : Rd rt S σ0 R m0 d σ P C N M X m)
    (hs : ∀ r, calleeSaved r = true → reg m1 r = reg m r)
    (h' : St rt S 560 σ0 [] R (hd m0) m0 d' σ' (bufBlk P C.toNat) (exR P C N M (reg m0 .rdi) X) [] m1) :
    Rd rt S σ0 R m0 d' σ' P C N M X m1 :=
  ⟨h', h.hM, (hs .rbx rfl).trans h.rbx, (hs .r14 rfl).trans h.r14, by rw [hs .r13 rfl]; exact h.pos,
    by rw [hs .r13 rfl]; exact h.room, h.ini⟩

/-- `N` is a length. -/
theorem Lp.lt (h : Lp rt S σ0 R m0 d σ P C N M m) : N.toNat ≤ C.toNat ∧ C.toNat < 2 ^ 63 :=
  ⟨h.le, h.st.buf_lt fun _ h ↦ h⟩

omit [Host] in
/-- Twice a size whose highest bit is clear. -/
theorem twice [Kraken.Labels] {env : Env} {a : Sym} (h : a.eval env ≠ 0#64)
    (hc : (SBool.not (.msb .W64 (.bin .and .W64 a a))).eval env = true) :
    (Sym.bin .add .W64 a a).eval env ≠ 0#64 := by
  have h1 := HashSet.not_true hc
  rw [SBool.eval, and64, low_W64, BitVec.msb_eq_decide, decide_eq_false_iff_not] at h1
  have h1' : ¬ 2 ^ 63 ≤ (a.eval env).toNat := h1
  rw [add64]
  intro h0
  have h2 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, show (0#64).toNat = 0 from rfl] at h2
  exact h (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))

omit [Host] in
theorem neg1_ne : neg1 ≠ 0#64 := by decide

variable (hp : NativeRustcX64.Placed code k) (c : Ctx rt S 560 σ0 tb [] R (hd m0) m0)
include hp c

/-! ## The size of the next read -/

omit hp c in
/-- A new size, and the next round. -/
theorem next (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hi : Ini C st.data) (more : More rt S k σ0 R m0 n) (hn : n < N.toNat)
    {ret : BitVec 64} {lf : Leaf} {st1 : MachineState}
    (hf : Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat) (exW P C N) [] (wenv 560 m0 (hdr (hd m0) ++ []) []
      st.data ret) k [(0, 472, 480)] st.data lf st1) (x : Sym)
    (hx : x.eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data ret) ≠ 0#64)
    (h1 : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
    (h2 : lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int))) (h3 : keepsAll [.r13, .rbx, .r14, .rcx] lf.S = true)
    (h4 : ((List.range 8).all fun i ↦ decide (findWrite 0 (472 + i) lf.S.mem = some (x, i))) = true)
    (hstop : lf.stop = .at 216) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 := by
  have hk : ∀ r ∈ [Reg64.r13, .rbx, .r14, .rcx], reg st1.data r = reg st.data r := fun r hr ↦
    hf.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h3 r hr))
  have hpc := hf.pc
  rw [hstop] at hpc
  refine more σ P C N _ st1 hn ⟨((hf.state 8 h1 h2).fadd (hf.fw 472 x 8 (lt8 _) (by decide) h4)).sub (fun q hq ↦ ?_)
    fun _ h ↦ h, h.le, hx, (hk _ (by simp)).trans h.r13, (hk _ (by simp)).trans h.rbx, (hk _ (by simp)).trans h.r14⟩
    (.inl ⟨hpc, hi.of_reg (hk _ (by simp))⟩)
  simp only [exL, exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl <;> simp

theorem at349 (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hi : Ini C st.data) (more : More rt S k σ0 R m0 n) (hn : n < N.toNat)
    (hpc : st.pc = Host.addrOf (k + 349)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hv : ∀ {ret : BitVec 64}, (Sym.load 0 472 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data ret) ≠ 0#64 :=
    fun {ret} ↦ by rw [h.st.fl (o := 472) (x := M) (by simp)]; exact h.hM
  exact h.st.go0 (n := 1) c hp w349 hpc 0 (exW P C N) [] [(0, 472, 480)] (hr0 h.st)
    ⟨fun st1 hf ↦ next h hi more hn hf (.bin .add .W64 (.load 0 472 8) (.load 0 472 8)) (twice hv hf.hc.1) rfl rfl
        (by decide +kernel) (by decide +kernel) rfl,
      fun st1 hf ↦ next h hi more hn hf (.lit 18446744073709551615) neg1_ne rfl rfl (by decide +kernel)
        (by decide +kernel) rfl, trivial⟩

theorem at346 (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hi : Ini C st.data) (more : More rt S k σ0 R m0 n) (hn : n < N.toNat)
    (hpc : st.pc = Host.addrOf (k + 346)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st :=
  h.st.go0 (n := 1) c hp w346 hpc 0 (exL P C N M) [] [] (hr0 h.st)
    ⟨fun st1 hf ↦ more σ P C N M st1 hn (h.leaf hf rfl rfl (by decide +kernel))
        (.inl ⟨hf.pc, hi.of_reg (hf.hm.regs .rcx _ rfl)⟩),
      fun st1 hf ↦ at349 hp c (h.leaf hf rfl rfl (by decide +kernel)) (hi.of_reg (hf.hm.regs .rcx _ rfl)) more hn hf.pc,
      trivial⟩

theorem at356 (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hi : Ini C st.data) (more : More rt S k σ0 R m0 n) (hn : n < N.toNat)
    (hpc : st.pc = Host.addrOf (k + 356)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.st.go0 (n := 1) c hp w356 hpc 0 (exW P C N) [] [(0, 472, 480)] (hr0 h.st) ⟨fun st1 hf ↦ ?_, trivial⟩
  refine next h hi more hn hf (.ite (.cmp .eq .W8 (.load 0 464 1) (.lit 0)) (.lit 18446744073709551615)
    (.load 0 472 8)) ?_ rfl rfl (by decide +kernel) (by decide +kernel) rfl
  cases hz : (SBool.cmp .eq .W8 (.load 0 464 1) (.lit 0)).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data
      (Host.addrOf (k + 0)).toBitVec)
  · rw [HashSet.ite_false hz, h.st.fl (o := 472) (x := M) (by simp)]
    exact h.hM
  · rw [HashSet.ite_true hz]
    exact neg1_ne

/-- **After a read** of RAX bytes. -/
theorem at329 (D : Deps rt S tb e s) (h : Rd rt S σ0 R m0 8 σ P C N M X st.data)
    (hc : (reg st.data .rax).toNat ≤ (reg st.data .r13).toNat) (more : More rt S k σ0 R m0 N.toNat)
    (hpc : st.pc = Host.addrOf (k + 329)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hroom := h.room
  have hC := C.isLt
  have hN : ((Sym.bin .add .W64 (.reg .rax) (.reg .r14)).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
        (reg st.data .rax).toNat + N.toNat := by
    rw [add64]
    show (reg st.data .rax + reg st.data .r14).toNat = _
    rw [h.r14, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h13 : (Sym.load 0 456 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) =
      reg m0 .rdi := h.st.fl (o := 456) (by simp)
  have key : ∀ {lf : Leaf} {st1 : MachineState}, Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat)
      [(488, C), (496, P), (472, M), (448, X)] [] (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) k
        [(0, 504, 512)] st.data lf st1 → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) →
      lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int)) → lf.S.reg .r13 = some (.load 0 456 8) →
      lf.S.reg .rbx = some (.reg .rbx) → lf.S.reg .r14 = some (.bin .add .W64 (.reg .rax) (.reg .r14)) →
      ((List.range 8).all fun i ↦ decide (findWrite 0 (504 + i) lf.S.mem =
        some (.bin .add .W64 (.reg .rax) (.reg .r14), i))) = true →
      Lp rt S σ0 R m0 8 σ P C ((Sym.bin .add .W64 (.reg .rax) (.reg .r14)).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)) M st1.data :=
    fun {lf st1} hf h1 h2 h3 h4 h5 h6 ↦ by
      refine ⟨((hf.state 8 h1 h2).fadd (hf.fw 504 _ 8 (lt8 _) (by decide) h6)).sub (fun q hq ↦ ?_) fun _ h ↦ h,
        by rw [hN]; omega, h.hM, (hf.hm.regs .r13 _ h3).trans h13, (hf.hm.regs .rbx _ h4).trans h.rbx,
        hf.hm.regs .r14 _ h5⟩
      simp only [exL, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl <;> simp
  -- The initialized bytes' end: the smaller of the old one and the end of the bytes that the read may fill.
  have ini : ∀ {st1 : MachineState}, reg st1.data .rcx = (Sym.ite (.cmp .ult .W64 (.load 0 448 8) (.load 0 440 8))
      (.load 0 448 8) (.load 0 440 8)).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data
        (Host.addrOf (k + 0)).toBitVec) → Ini C st1.data := fun {st1} h1 ↦ by
    have hX := h.ini
    have h2 := HashSet.min_le (env := wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)
      (a := .load 0 448 8) (b := .load 0 440 8)
    rw [h.st.fl (o := 448) (x := X) (by simp)] at h2
    unfold Ini
    rw [h1]
    exact Nat.le_trans h2 hX
  refine h.st.go0 (n := 1) c hp w329 hpc 0 [(488, C), (496, P), (472, M), (448, X)] [] [(0, 504, 512)] (hr0 h.st)
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · -- The end of the file.
    have h1 := key hf rfl rfl rfl rfl rfl (by decide +kernel)
    refine at412 hp c D (h1.st.sub (fun q hq ↦ ?_) fun _ h ↦ h) h1.le h1.r13 (fun h0 ↦ absurd ?_ h0) hf.pc
    · simp only [exL, exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> simp
    · rw [show reg st1.data .r12 = 0#64 from hf.hm.regs .r12 _ rfl]
      rfl
  all_goals
    have hne : (reg st.data .rax).toNat ≠ 0 := fun h0 ↦ ne64 hf.hc.2.1 (BitVec.eq_of_toNat_eq h0)
  · exact at356 hp c (key hf rfl rfl rfl rfl rfl (by decide +kernel)) (ini (hf.hm.regs .rcx _ rfl)) more
      (by rw [hN]; omega) hf.pc
  · exact at346 hp c (key hf rfl rfl rfl rfl rfl (by decide +kernel)) (ini (hf.hm.regs .rcx _ rfl)) more
      (by rw [hN]; omega) hf.pc

/-! ## A read that fails -/

/-- **After a failure**: read again if `errno` is `EINTR`, else the reads end with an error. -/
theorem failed (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : Rd rt S σ0 R m0 8 σ P C N M X st.data) (h12 : reg st.data .r12 = P + BitVec.ofNat 64 N.toNat)
    (hax : reg st.data .rax = e) (hen : ErrnoOwned σ st.data.dmem e) (hpc : st.pc = Host.addrOf (k + 313))
    {Q : MachineState → Prop} (hQ : ∀ s, Goal rt S σ0 m0 s → Q s)
    (again : ∀ st', st'.pc = Host.addrOf (k + 304) → Rd rt S σ0 R m0 8 σ P C N M X st'.data →
      reg st'.data .r12 = P + BitVec.ofNat 64 N.toNat → OwnSame σ st.data st'.data → Interrupted st.data.dmem e →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  -- What follows once `OS_FUNCTIONS` is std's table.
  have from318 : ∀ st', st'.pc = Host.addrOf (k + 318) → Rd rt S σ0 R m0 8 σ P C N M X st'.data →
      reg st'.data .r12 = P + BitVec.ofNat 64 N.toNat → OwnSame σ st.data st'.data →
      WordAt st'.data.dmem osf 8 (la hrkOsTable).toNat →
      reg st'.data .r15 = ((BitVec.ofNat 64 (wordOf st.data.dmem e 4)).setWidth 32).signExtend 64 →
      Eventually (step1 Host.exe) Q st' := fun st1 hpc1 h1 h121 ho1 hosf h15 ↦ by
    obtain ⟨t1, t2⟩ := c.tab_rd h1.st.body
    refine h1.st.go c hp w318 [] [(osf, 8), (la hrkOsTable, 24)] hpc1 322 (exR P C N M (reg m0 .rdi) X) [] [(0, 0, 8)]
      (hr0 h1.st) (fun _ h ↦ nomatch h) .nil (fun r hr ↦ ?_) ⟨rfl, rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial
      ⟨fun st2 hf ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨c.osf_rd h1.st.body.kept, fun _ h ↦ nomatch h⟩
      · exact ⟨t1, fun _ h ↦ nomatch h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine WordAt.bytes ?_
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hosf
      · exact WordAt.bytes t2
    have h2 := h1.leaf hf (d := 0) rfl rfl (by decide +kernel)
    have ho2 := hf.own c h1.st.body rfl fun _ h ↦ nomatch h
    have hdi : reg st2.data .rdi = ((reg st1.data .r15).setWidth 32).setWidth 64 := hf.hm.regs .rdi _ rfl
    refine Eventually.bind (h2.st.intrC hi c hf.pc) fun st3 ⟨⟨g1, g2⟩, g3, g4, g5⟩ ↦ ?_
    have h3 := h2.back g3 g2
    have ho3 : OwnSame σ st.data st3.data := (ho1.trans ho2).trans fun q _ ↦ by rw [g4]
    have h123 : reg st3.data .r12 = P + BitVec.ofNat 64 N.toNat :=
      ((g3 .r12 rfl).trans (hf.hm.regs .r12 _ rfl)).trans h121
    refine h3.st.go0 (n := 1) c hp w322 g1 0 (exR P C N M (reg m0 .rdi) X) [] [] (hr0 h3.st)
      ⟨fun st4 hf4 ↦ ?_, fun st4 hf4 ↦ ?_, trivial⟩
    · have hne := of_decide_eq_false (Read.zero8.symm.trans (not_true hf4.hc.1))
      have hin : Interrupted st.data.dmem e := by
        have h4 : (reg st2.data .rdi).setWidth 32 = 4#32 := Classical.byContradiction fun hc ↦ hne (g5.mpr hc)
        rw [hdi, h15] at h4
        exact Read.errno_four h4
      exact again st4 hf4.pc (h3.leaf hf4 rfl rfl (by decide +kernel)) ((hf4.hm.regs .r12 _ rfl).trans h123)
        (ho3.trans (hf4.own c h3.st.body rfl fun _ h ↦ nomatch h)) hin
    · have h4 := h3.leaf hf4 (d := 8) rfl rfl (by decide +kernel)
      refine h4.st.go0 (n := 1) c hp w364 hf4.pc 0 [(488, C), (496, P)] [] [(0, 504, 512)] (hr0 h4.st)
        ⟨fun st5 hf5 ↦ ?_, trivial⟩
      have w1 := hf5.fw 504 (.reg .r14) 8 (lt8 _) (by decide) (by decide +kernel)
      rw [show (Sym.reg .r14).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st4.data (Host.addrOf (k + 0)).toBitVec) = N
        from h4.r14] at w1
      have hle : N.toNat ≤ C.toNat := by
        have := h.room
        omega
      refine (at412 hp c D (((hf5.state 8 rfl rfl).fadd w1).sub (fun q hq ↦ ?_) fun _ h ↦ h) hle
        ((hf5.hm.regs .r13 _ rfl).trans (h4.st.fl (o := 456) (by simp))) (fun _ ↦ ?_) hf5.pc).mono hQ
      · simp only [exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with rfl | rfl | rfl <;> simp
      · unfold IoErrOk
        rw [show reg st5.data .r14 = (Sym.bin .or .W64 (.bin .shl .W64 (.reg .r15) (.lit 32)) (.lit 2)).eval
          (wenv 560 m0 (hdr (hd m0) ++ []) [] st4.data (Host.addrOf (k + 0)).toBitVec) from hf5.hm.regs .r14 _ rfl,
          PerfCores.tag_code]
        decide
  -- The test of `OS_FUNCTIONS`.
  have hld : (Sym.un (.sext .W32) .W64 (.load 3 0 4)).eval (wenv 560 m0 (hdr (hd m0) ++ []) [(osf, 8), (e, 4)] st.data
      (Host.addrOf (k + 0)).toBitVec) = ((BitVec.ofNat 64 (wordOf st.data.dmem e 4)).setWidth 32).signExtend 64 :=
    Read.errno_load (Env.base_eq (n := 4) rfl) hen.1
  have hosf := c.osf_rd h.st.body.kept
  refine h.st.go c hp w313 [] [(osf, 8), (e, 4)] hpc 0 (exR P C N M (reg m0 .rdi) X) [] [] (hr0 h.st)
    (fun _ h ↦ nomatch h) .nil (fun r hr ↦ ?_) ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h)
    ⟨hax.trans (BitVec.add_zero _).symm, trivial⟩ trivial ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hosf, fun _ h ↦ nomatch h⟩
    · exact ⟨h.st.errno_rd c hen, fun _ h ↦ nomatch h⟩
  · -- It is not std's table yet.
    have h1 := h.leaf hf (d := 8) rfl rfl (by decide +kernel)
    have ho1 := hf.own c h.st.body rfl fun _ h ↦ nomatch h
    have hosf1 := c.osf_rd h1.st.body.kept
    refine h1.st.go c hp w325 [(osf, 8)] [] hf.pc 0 (exR P C N M (reg m0 .rdi) X) [] [(2, 0, 8)] (hr0 h1.st)
      (fun x hx ↦ ?_) (List.pairwise_singleton _ _) (fun _ h ↦ nomatch h) ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
      trivial ⟨fun st2 hf2 ↦ ?_, trivial⟩
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨hosf1, fun _ h ↦ .inl (osf_wr h)⟩
    have w1 := word_written hf2.hm (r := 2) (o := 0) (n := 8) (b := osf) (sz := 8) rfl (by decide)
      (v := .label hrkOsTable) (by decide +kernel) (lt8 _)
    rw [show osf + BitVec.ofNat 64 0 = osf from BitVec.add_zero _] at w1
    refine from318 st2 hf2.pc (h1.leaf hf2 rfl rfl (by decide +kernel))
      (((hf2.hm.regs .r12 _ rfl).trans (hf.hm.regs .r12 _ rfl)).trans h12)
      (ho1.trans (hf2.own c h1.st.body rfl fun x hx ↦ ?_)) w1
      (((hf2.hm.regs .r15 _ rfl).trans (hf.hm.regs .r15 _ rfl)).trans hld)
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hosf1.1.2.2.1, fun _ h ↦ osf_wr h⟩
  · refine from318 st1 hf.pc (h.leaf hf rfl rfl (by decide +kernel)) ((hf.hm.regs .r12 _ rfl).trans h12)
      (hf.own c h.st.body rfl fun _ h ↦ nomatch h) ?_ ((hf.hm.regs .r15 _ rfl).trans hld)
    refine (Read.osf_tab (Env.base_eq (n := 8) rfl) hosf.1.2.1
      (of_decide_eq_true (eq64.symm.trans (not_false hf.hc.1)))).of_agree fun i hi ↦ hf.same _ fun ⟨_, h, _⟩ ↦ nomatch h

/-! ## The read -/

/-- **The read.** One that fails with `EINTR` is made again (`ask_loop`). -/
theorem reads (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) : ∀ σ (st : MachineState),
      Rd rt S σ0 R m0 8 σ P C N M X st.data → reg st.data .r12 = P + BitVec.ofNat 64 N.toNat →
      st.pc = Host.addrOf (k + 304) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  intro σ st h h12 hpc
  refine ask_loop (e := e) (l := "read") (by decide) (a := Host.addrOf (k + 310)) (sp := fr 560 m0 + 8#64)
    (Inv := fun s ↦ ∃ σ, Rd rt S σ0 R m0 8 σ P C N M X s.data ∧ reg s.data .r12 = P + BitVec.ofNat 64 N.toNat ∧ s.pc = Host.addrOf (k + 304))
    (fun _ h ↦ .inr h) ?_ ⟨σ, h, h12, hpc⟩
  clear h h12 hpc
  intro st ⟨σ, h, h12, hpc⟩
  refine h.st.goS (n := 1) (l := "read") c hp w304 (by unfold Slot; decide +kernel) rfl hpc 310
    (exR P C N M (reg m0 .rdi) X) [] [(0, 0, 8)] (hr0 h.st) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.read.2
  have h1 := h.leaf hf (d := 0) rfl rfl (by decide +kernel)
  have hdx : reg st1.data .rdx = reg st1.data .r13 :=
    (hf.hm.regs .rdx (.reg .r13) rfl).trans (hf.hm.regs .r13 (.reg .r13) rfl).symm
  have hsi : reg st1.data .rsi = P + BitVec.ofNat 64 N.toNat := (hf.hm.regs .rsi _ rfl).trans h12
  have hpos := h1.pos
  have hroom := h1.room
  have hb : (P, C.toNat) ∈ bufBlk P C.toNat := mem_buf (by omega)
  have hblk := h1.st.blkC c hS hb hroom
  have hsp : rspOf st1.data + 8#64 = fr 560 m0 + 8#64 := by rw [h1.st.rsp0]
  refine .done _ (.inr ⟨hf.pc.1, hf.pc.2, hsp, errnoFrom D.errno.1 (h1.st.call0 c D.errno.2).1, Eventually.bind ((D.read.1 σ).out hf.pc.1 ⟨(h1.st.call0 c hS).1, by rw [hdx]; exact hpos, by
    rw [hdx, hsi]; exact hblk⟩) fun st2 h2 ↦ ?_⟩)
  rcases h2 with ⟨g1, g2, g3, g4⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  refine .done _ (.inr ⟨g1.trans hf.pc.2, g2.trans hsp, ?_⟩)
  rw [hdx, hsi] at g3
  unfold CountOk at g4
  rw [hdx] at g4
  obtain ⟨σ1, e1⟩ := Read.eff_of_io g3
  have e2 := eff_hold (L := bufBlk P C.toNat) e1 fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    rw [addr_add]
    exact h1.st.buf_in (fun _ h ↦ h) (by omega)
  have h2 := h1.st.call c hS e2 g2 (L' := []) (by rw [List.append_nil]) [] [] (fun _ h ↦ h.elim)
    (exR P C N M (reg m0 .rdi) X) [] rfl rfl rfl (fun _ h ↦ h) fun _ h ↦ h
  rw [List.append_nil] at h2
  have h3 := h1.back e1.post.1.1 h2
  have h123 : reg st2.data .r12 = P + BitVec.ofNat 64 N.toNat :=
    ((e1.post.1.1 .r12 rfl).trans (hf.hm.regs .r12 _ rfl)).trans h12
  have h13 : reg st2.data .r13 = reg st1.data .r13 := e1.post.1.1 .r13 rfl
  have hneg : BitVec.ofNat 64 18446744073709551615 = -1#64 := Read.ofNat_neg1 (by decide)
  refine h3.st.goS (n := 1) (l := "__errno_location") c hp w310 (by unfold Slot; decide +kernel) rfl (g1.trans hf.pc.2)
    313 (exR P C N M (reg m0 .rdi) X) [] [(0, 0, 8)] (hr0 h3.st) ⟨fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
  · -- A count.
    have hne := of_decide_eq_false (eq64.symm.trans (not_true hf3.hc.1))
    have h4 := h3.leaf hf3 (d := 8) rfl rfl (by decide +kernel)
    refine (at329 hp c D h4 ?_ more hf3.pc).mono fun _ ↦ .inl
    rw [show reg st3.data .rax = reg st2.data .rax from hf3.hm.regs .rax _ rfl,
      show reg st3.data .r13 = reg st2.data .r13 from hf3.hm.regs .r13 _ rfl, h13]
    exact g4.resolve_left fun h ↦ hne (h.trans hneg.symm)
  · -- `-1`.
    have hax : reg st2.data .rax = -1#64 := (of_decide_eq_true (eq64.symm.trans (not_false hf3.hc.1))).trans hneg
    have h4 := h3.leaf hf3 (d := 0) rfl rfl (by decide +kernel)
    have ho4 := hf3.own c h3.st.body rfl fun _ h ↦ nomatch h
    refine Eventually.bind (h4.st.errnoC c D.errno.1 D.errno.2 hf3.pc rfl)
      fun st5 ⟨⟨r1, r2⟩, r3, r4, r5, r6, _⟩ ↦ ?_
    refine failed hp c D hi (h4.back r3 r2) (((r3 .r12 rfl).trans (hf3.hm.regs .r12 _ rfl)).trans h123) r4 r5 r1
      (fun _ ↦ .inl) fun st6 q1 q2 q3 q4 hin ↦ ?_
    have hin2 : Interrupted st2.data.dmem e := by
      unfold Interrupted at hin ⊢
      exact (wordOf_congr fun i hi ↦ (ho4.trans r6) _ (r5.2.2 i hi)).symm.trans hin
    exact .done _ (.inr ⟨.inr (.inl ⟨rfl, hax, hin2⟩), σ1, q2, q3, q1⟩)

/-! ## The size of the read, and the growth -/

/-- The address and the size, at most `2 ^ 63 - 1`. -/
theorem at296 (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) (h : Rq rt S σ0 R m0 8 σ P C N M st.data)
    (hpc : st.pc = Host.addrOf (k + 296)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.st.go0 (n := 1) c hp w296 hpc 0 (exQ P C N M (reg m0 .rdi)) [] [(0, 448, 456)] (hr0 h.st)
    ⟨fun st1 hf ↦ ?_, trivial⟩
  have h13 := hf.hm.regs .r13 (.ite (.not (.cmp .ult .W64 (.reg .r13) (.lit 9223372036854775807)))
    (.lit 9223372036854775807) (.reg .r13)) rfl
  obtain ⟨p1, p2⟩ := Read.pick (env := wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)
    (a := .reg .r13) (b := .lit 9223372036854775807)
  have hroom := h.room
  have p1' : (reg st1.data .r13).toNat ≤ (reg st.data .r13).toNat := (congrArg BitVec.toNat h13).trans_le p1
  have p2' : 0 < (reg st1.data .r13).toNat := Nat.lt_of_lt_of_eq (p2 h.pos (by rw [Sym.eval]; decide))
    (congrArg BitVec.toNat h13).symm
  have h12 : reg st1.data .r12 = P + BitVec.ofNat 64 N.toNat := by
    refine (hf.hm.regs .r12 (.bin .add .W64 (.reg .r14) (.load 0 496 8)) rfl).trans (add64.trans ?_)
    rw [h.st.fl (o := 496) (x := P) (by simp)]
    show reg st.data .r14 + P = _
    rw [h.r14, ofNat_self, BitVec.add_comm]
  have h1 : Rd rt S σ0 R m0 8 σ P C N M (reg st.data .rcx) st1.data :=
    ⟨(hf.state 8 rfl rfl).fadd (hf.fw 448 (.reg .rcx) 8 (lt8 _) (by decide) (by decide +kernel)), h.hM,
      (hf.hm.regs .rbx _ rfl).trans h.rbx, (hf.hm.regs .r14 _ rfl).trans h.r14, p2', by omega, h.ini⟩
  exact reads hp c D hi more σ st1 h1 h12 hf.pc

/-- The size, at most the next read's. -/
theorem at290 (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) (h : Rq rt S σ0 R m0 8 σ P C N M st.data)
    (hpc : st.pc = Host.addrOf (k + 290)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.st.go0 (n := 1) c hp w290 hpc 0 (exQ P C N M (reg m0 .rdi)) [] [(0, 440, 448)] (hr0 h.st)
    ⟨fun st1 hf ↦ ?_, trivial⟩
  have h13 := hf.hm.regs .r13 (.ite (.not (.cmp .ult .W64 (.reg .r13) (.load 0 472 8))) (.load 0 472 8) (.reg .r13)) rfl
  obtain ⟨p1, p2⟩ := Read.pick (env := wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)
    (a := .reg .r13) (b := .load 0 472 8)
  have hroom := h.room
  have p1' : (reg st1.data .r13).toNat ≤ (reg st.data .r13).toNat := (congrArg BitVec.toNat h13).trans_le p1
  have p2' : 0 < (reg st1.data .r13).toNat := Nat.lt_of_lt_of_eq (p2 h.pos (by
    rw [h.st.fl (o := 472) (x := M) (by simp)]
    exact Nat.pos_of_ne_zero fun h0 ↦ h.hM (BitVec.eq_of_toNat_eq h0))) (congrArg BitVec.toNat h13).symm
  exact at296 hp c D hi more ⟨hf.state 8 rfl rfl, h.hM, (hf.hm.regs .rbx _ rfl).trans h.rbx,
    (hf.hm.regs .r14 _ rfl).trans h.r14, p2', by omega, h.ini.of_reg (hf.hm.regs .rcx _ rfl)⟩ hf.pc

/-- **At least 32 bytes are free.** The slice up to the end of the initialized bytes is in the block, so its check
passes. -/
theorem at274 (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hin : Ini C st.data)
    (hfree : 32 ≤ C.toNat - N.toNat)
    (hpc : st.pc = Host.addrOf (k + 274)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨hle, hlt⟩ := h.lt
  have e1 : ((Sym.bin .add .W64 (.reg .r14) (.lit 32)).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat = N.toNat + 32 := by
    rw [add64]
    show (reg st.data .r14 + BitVec.ofNat 64 32).toNat = _
    rw [h.r14, BitVec.toNat_add, show (BitVec.ofNat 64 32).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have e2 : ((Sym.bin .sub .W64 (.reg .rbx) (.reg .r14)).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat = C.toNat - N.toNat := by
    rw [sub64]
    show (reg st.data .rbx - reg st.data .r14).toNat = _
    rw [h.rbx, h.r14, PerfCores.nsub hle]
  have e3 : N.toNat + 32 < (reg st.data .rcx).toNat → ((Sym.bin .sub .W64 (.reg .rcx) (.reg .r14)).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
        (reg st.data .rcx).toNat - N.toNat := fun h2 ↦ by
    rw [sub64]
    show (reg st.data .rcx - reg st.data .r14).toNat = _
    rw [h.r14, PerfCores.nsub (by omega)]
  have mk : ∀ {lf : Leaf} {st1 : MachineState}, Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat) (exL P C N M) []
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) k [(0, 0, 8), (0, 440, 464)] st.data
        lf st1 → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) →
      lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int)) → lf.S.reg .rbx = some (.reg .rbx) →
      lf.S.reg .r14 = some (.reg .r14) → lf.S.reg .rcx = some (.reg .rcx) →
      ((List.range 8).all fun i ↦ decide (findWrite 0 (456 + i) lf.S.mem = some (.reg .r13, i))) = true →
      0 < (reg st1.data .r13).toNat → N.toNat + (reg st1.data .r13).toNat ≤ C.toNat →
      Rq rt S σ0 R m0 8 σ P C N M st1.data := fun {lf st1} hf h1 h2 h3 h4 h8 h5 h6 h7 ↦ by
    have w1 := hf.fw 456 (.reg .r13) 8 (lt8 _) (by decide) h5
    rw [show (Sym.reg .r13).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) =
      reg m0 .rdi from h.r13] at w1
    refine ⟨((hf.state 8 h1 h2).fadd w1).sub (fun q hq ↦ ?_) fun _ h ↦ h, h.hM, (hf.hm.regs .rbx _ h3).trans h.rbx,
      (hf.hm.regs .r14 _ h4).trans h.r14, h6, h7, hin.of_reg (hf.hm.regs .rcx _ h8)⟩
    simp only [exQ, exL, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  refine h.st.go0 (n := 1) c hp w274 hpc 0 (exL P C N M) [] [(0, 0, 8), (0, 440, 464)] (hr0 h.st)
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · have h13 : (reg st1.data .r13).toNat = C.toNat - N.toNat :=
      (congrArg BitVec.toNat (hf.hm.regs .r13 (.bin .sub .W64 (.reg .rbx) (.reg .r14)) rfl)).trans e2
    exact at290 hp c D hi more (mk hf rfl rfl rfl rfl rfl (by decide +kernel) (by omega) (by omega)) hf.pc
  · -- The slice's bound check does not fail.
    have h2 := ugt64 hf.hc.2.1
    rw [e1] at h2
    have h3 := HashSet.max_lt hf.hc.1
    rw [e2, e3 h2] at h3
    have hin' : (reg st.data .rcx).toNat ≤ C.toNat := hin
    omega
  · have h2 := ugt64 hf.hc.2.1
    rw [e1] at h2
    have h3 := le_max hf.hc.1
    rw [e2] at h3
    have e3 := e3 h2
    have h2' : N.toNat + 32 < (reg st.data .rcx).toNat := h2
    have h13 : (reg st1.data .r13).toNat = (reg st.data .rcx).toNat - N.toNat :=
      (congrArg BitVec.toNat (hf.hm.regs .r13 (.bin .sub .W64 (.reg .rcx) (.reg .r14)) rfl)).trans e3
    rw [e3] at h3
    exact at296 hp c D hi more (mk hf rfl rfl rfl rfl rfl (by decide +kernel) (by omega) (by omega)) hf.pc

/-- **The new block**, of `X` bytes at `q`, is the `Vec`'s. -/
theorem blocked (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) {q X : BitVec 64}
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk q X.toNat) [(504, N), (472, M), (16, q)] [] st.data)
    (hM : M ≠ 0#64) (hX : N.toNat + 32 ≤ X.toNat) (h13 : reg st.data .r13 = reg m0 .rdi) (h14 : reg st.data .r14 = N)
    (h15 : reg st.data .r15 = X) (hpc : st.pc = Host.addrOf (k + 265)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w265 hpc 0 [(504, N), (472, M)] [] [(0, 456, 464), (0, 488, 504)] (hr0 h)
    ⟨fun st1 hf ↦ ?_, trivial⟩
  have w1 := hf.fw 488 (.reg .r15) 8 (lt8 _) (by decide) (by decide +kernel)
  have w2 := hf.fw 496 (.load 0 16 8) 8 (lt8 _) (by decide) (by decide +kernel)
  have w3 := hf.fw 456 (.reg .r13) 8 (lt8 _) (by decide) (by decide +kernel)
  rw [show (Sym.reg .r15).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) = X
    from h15] at w1
  rw [h.fl (o := 16) (x := q) (by simp)] at w2
  rw [show (Sym.reg .r13).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) =
    reg m0 .rdi from h13] at w3
  have e13 : (reg st1.data .r13).toNat = X.toNat - N.toNat := by
    refine (congrArg BitVec.toNat ((hf.hm.regs .r13 (.bin .sub .W64 (.reg .r15) (.reg .r14)) rfl).trans sub64)).trans ?_
    show (reg st.data .r15 - reg st.data .r14).toNat = _
    rw [h15, h14, PerfCores.nsub (by omega)]
  refine at290 hp c D hi more ⟨((((hf.state 8 rfl rfl).fadd w1).fadd w2).fadd w3).sub (fun x hx ↦ ?_) fun _ h ↦ h, hM,
    (hf.hm.regs .rbx _ rfl).trans h15, (hf.hm.regs .r14 _ rfl).trans h14, by omega, by omega, ?_⟩ hf.pc
  swap
  · unfold Ini
    rw [show reg st1.data .rcx = reg st.data .r14 from hf.hm.regs .rcx _ rfl, h14]
    omega
  simp only [exQ, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The growth succeeded**: the word at `8` is `0`. -/
theorem grown (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) {q X : BitVec 64}
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk q X.toNat) [(504, N), (472, M), (16, q)] [] st.data)
    (hw : WordAt st.data.dmem (fr 560 m0 + BitVec.ofNat 64 8) 8 0) (hM : M ≠ 0#64) (hX : N.toNat + 32 ≤ X.toNat)
    (h13 : reg st.data .r13 = reg m0 .rdi) (h14 : reg st.data .r14 = N) (h15 : reg st.data .r15 = X)
    (hpc : st.pc = Host.addrOf (k + 263)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have h0 : (Sym.load 0 8 4).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 0 := load_fr (word_low hw (by decide) (by decide))
  refine h.go0 (n := 1) c hp w263 hpc 0 [(504, N), (472, M), (16, q)] [] [] (hr0 h)
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · have h1 : CmpOp.apply .eq .W32 ((Sym.load 0 8 4).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data
        (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 1) = true := hf.hc.1
    rw [h0] at h1
    exact absurd h1 (by decide)
  exact blocked hp c D hi more (hf.state 8 rfl rfl) hM hX ((hf.hm.regs .r13 _ rfl).trans h13)
    ((hf.hm.regs .r14 _ rfl).trans h14) ((hf.hm.regs .r15 _ rfl).trans h15) hf.pc

/-- **Fewer than 32 bytes free**: the `Vec` grows. AL says whether they are. -/
theorem at245 (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hin : Ini C st.data)
    (hal : (reg st.data .rax).setWidth 8 = 0#8 → 32 ≤ C.toNat - N.toNat) (hpc : st.pc = Host.addrOf (k + 245)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨hle, hlt⟩ := h.lt
  refine h.st.go0 (n := 1) c hp w245 hpc 263 (exL P C N M) [] [(0, 0, 8), (0, 432, 440)] (hr0 h.st)
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · exact at274 hp c D hi more (h.leaf hf rfl rfl (by decide +kernel)) (hin.of_reg (hf.hm.regs .rcx _ rfl))
      (hal (of_decide_eq_true (Read.zero8.symm.trans hf.hc.1))) hf.pc
  · have h1 := h.leaf hf (d := 8) rfl rfl (by decide +kernel)
    refine at410 hp c D (h1.st.sub (fun q hq ↦ ?_) fun _ h ↦ h) hle h1.r13 hf.pc
    simp only [exL, exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl <;> simp
  have h1 := h.leaf hf (d := 0) rfl rfl (by decide +kernel)
  have hS := D.fing.2
  -- The new size.
  have a1 : ((Sym.bin .add .W64 (.reg .r14) (.lit 32)).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 263)).toBitVec)).toNat = N.toNat + 32 := by
    rw [add64]
    show (reg st.data .r14 + BitVec.ofNat 64 32).toNat = _
    rw [h.r14, BitVec.toNat_add, show (BitVec.ofNat 64 32).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have a2 : ((Sym.bin .add .W64 (.reg .rbx) (.reg .rbx)).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 263)).toBitVec)).toNat = C.toNat + C.toNat := by
    rw [add64]
    show (reg st.data .rbx + reg st.data .rbx).toNat = _
    rw [h.rbx, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨b1, b2⟩ := max2 (env := wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 263)).toBitVec)
    (a := .bin .add .W64 (.reg .r14) (.lit 32)) (b := .bin .add .W64 (.reg .rbx) (.reg .rbx))
  have c1 := hf.hm.regs .rcx (.ite (.and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .r14) (.lit 32))
    (.bin .add .W64 (.reg .rbx) (.reg .rbx)))) (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 32))
      (.bin .add .W64 (.reg .rbx) (.reg .rbx))))) (.bin .add .W64 (.reg .r14) (.lit 32))
        (.bin .add .W64 (.reg .rbx) (.reg .rbx))) rfl
  have c2 := hf.hm.regs .r15 (.ite (.and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .r14) (.lit 32))
    (.bin .add .W64 (.reg .rbx) (.reg .rbx)))) (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 32))
      (.bin .add .W64 (.reg .rbx) (.reg .rbx))))) (.bin .add .W64 (.reg .r14) (.lit 32))
        (.bin .add .W64 (.reg .rbx) (.reg .rbx))) rfl
  rw [a1] at b1
  rw [a2] at b2
  rw [← c1] at b1 b2
  have h15 := c2.trans c1.symm
  have hdi : reg st1.data .rdi = fr 560 m0 + BitVec.ofNat 64 8 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 8)
  have hsi : reg st1.data .rsi = C := (hf.hm.regs .rsi _ rfl).trans h.rbx
  have hdx : reg st1.data .rdx = P := (hf.hm.regs .rdx _ rfl).trans (h.st.fl (o := 496) (by simp))
  obtain ⟨ho, hob⟩ := h1.st.fOut c hS (o := 8) (n := 24) (by decide) (by decide) (by decide)
  have b1' : N.toNat + 32 ≤ (reg st1.data .rcx).toNat := b1
  have b2' : C.toNat + C.toNat ≤ (reg st1.data .rcx).toNat := b2
  generalize hXe : reg st1.data .rcx = X at b1' b2'
  refine Eventually.bind (stop_apply (D.fing.1 σ) hf.pc.1 ⟨?_, ?_, ?_, ?_, ?_, hf.hm.regs .r8 _ rfl,
    hf.hm.regs .r9 _ rfl⟩) fun st2 h2 ↦ ?_
  · rw [hdx, hsi]
    exact h1.st.callOk c hS (L' := []) (by rw [List.append_nil])
  · rw [hdi]; exact ho.1
  · rw [hdx, hsi, hdi]; exact hob
  · rw [hXe]; omega
  · rw [hsi, hXe]; omega
  rcases h2 with ⟨h2, h3, σ', h4⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hdi, hdx, hsi, hXe] at h4
  have hG : ∀ q, InRange (fr 560 m0 + BitVec.ofNat 64 8) 24 q → CallG 560 (hd m0) m0 [(8, 24)] [] q :=
    fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, hq⟩
  rcases h4 with ⟨w1, ef, -⟩ | ⟨q, w1, w2, -, ef, -⟩
  · -- The allocator has no memory.
    have h5 := h1.st.call c hS ef h3 (L' := []) (by rw [List.append_nil]) [(8, 24)] [] hG (exW P C N) [] rfl rfl rfl
      (by simp) (fun _ h ↦ h)
    rw [List.append_nil] at h5
    have h0 : (Sym.load 0 8 4).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 1 := load_fr (word_low w1 (by decide) (by decide))
    refine h5.go0 (n := 1) c hp w263 (h2.trans hf.pc.2) 0 (exW P C N) [] [] (hr0 h5)
      ⟨fun st3 hf3 ↦ at410 hp c D (hf3.state 8 rfl rfl) hle
          ((hf3.hm.regs .r13 _ rfl).trans ((ef.post.1.1 .r13 rfl).trans h1.r13)) hf3.pc, fun st3 hf3 ↦ ?_, trivial⟩
    have h1 : CmpOp.apply .eq .W32 ((Sym.load 0 8 4).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data
        (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 1) = false := hf3.hc.1
    rw [h0] at h1
    exact absurd h1 (by decide)
  · have h5 := h1.st.call c hS ef h3 (L' := []) (by rw [List.append_nil]) [(8, 24)] [] hG [(504, N), (472, M)] [] rfl
      rfl rfl (by simp) (fun _ h ↦ h)
    rw [List.append_nil, show [(q, X.toNat)] = bufBlk q X.toNat from (ite_eq_right (by omega)).symm] at h5
    rw [show fr 560 m0 + BitVec.ofNat 64 8 + 8#64 = fr 560 m0 + BitVec.ofNat 64 16 from addr_add _ 8 8] at w2
    refine grown hp c D hi more ((h5.fadd w2).sub (fun x hx ↦ ?_) fun _ h ↦ h) w1 h.hM b1'
      ((ef.post.1.1 .r13 rfl).trans h1.r13) ((ef.post.1.1 .r14 rfl).trans h1.r14)
      ((ef.post.1.1 .r15 rfl).trans (h15.trans hXe))
      (h2.trans hf.pc.2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp

/-! ## The probe -/

omit hp in
/-- **`small_probe_read`**: at most 32 bytes more, or an error. -/
theorem probe (D : Deps rt S tb e s) {j : Nat}
    (h : St rt S 560 σ0 [] R (hd m0) m0 0 σ (bufBlk P C.toNat) (exL P C N M) [] st.data) (hle : N.toNat ≤ C.toNat)
    (hsi : reg st.data .rsi = fr 560 m0 + BitVec.ofNat 64 488)
    (hpc : st.pc = Kraken.label! probeFileLabel ∧ retOf st.data = Host.addrOf (k + j)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧ ∃ σ' P' C' N',
      St rt S 560 σ0 [] R (hd m0) m0 8 σ' (bufBlk P' C'.toNat) (exL P' C' N' M) [] st'.data ∧ N'.toNat ≤ C'.toNat ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      ((reg st'.data .rax = 0#64 ∧ N'.toNat = N.toNat + (reg st'.data .rdx).toNat) ∨
        (reg st'.data .rax = 1#64 ∧ IoErrOk (reg st'.data .rdx) ∧ N'.toNat = N.toNat))) ∨ TopoOut st') st := by
  have hS := D.probe.2
  have a8 : fr 560 m0 + BitVec.ofNat 64 488 + 8#64 = fr 560 m0 + BitVec.ofNat 64 496 := addr_add _ 488 8
  have a16 : fr 560 m0 + BitVec.ofNat 64 488 + 16#64 = fr 560 m0 + BitVec.ofNat 64 504 := addr_add _ 488 16
  obtain ⟨ho, hob⟩ := h.fOut c hS (o := 488) (n := 24) (by decide) (by decide) (by decide)
  have w1 : WordAt st.data.dmem (fr 560 m0 + BitVec.ofNat 64 488) 8 C.toNat :=
    h.frm.saved (488, C) (List.mem_append_left _ (by simp))
  have w2 : WordAt st.data.dmem (fr 560 m0 + BitVec.ofNat 64 496) 8 P.toNat :=
    h.frm.saved (496, P) (List.mem_append_left _ (by simp))
  have w3 : WordAt st.data.dmem (fr 560 m0 + BitVec.ofNat 64 504) 8 N.toNat :=
    h.frm.saved (504, N) (List.mem_append_left _ (by simp))
  refine Eventually.mono (TopoOrOut.call (D.probe.1 σ P C.toNat N.toNat) hpc.1
    ⟨h.ioOk c hS (L' := []) (by rw [List.append_nil]), by rw [hsi]; exact ho, by rw [hsi]; exact hob, by
      rw [hsi]
      exact ⟨w1, by rw [a8]; exact w2, by rw [a16]; exact w3, hle⟩⟩) fun st2 h2 ↦ ?_
  refine h2.imp (fun ⟨h2, h3, σ', P', c', n', ef, hv, hr⟩ ↦ ?_) id
  obtain ⟨C', rfl⟩ := word_bv hv.1
  obtain ⟨N', rfl⟩ := word_bv hv.2.2.1
  rw [hsi] at ef hv
  obtain ⟨v1, v2, v3, v4⟩ := hv
  rw [a8] at v2
  rw [a16] at v3
  have h4 := h.call c hS ef h3 (L' := []) (by rw [List.append_nil]) [(488, 24)] [] (fun q hq ↦
    hq.elim (fun hq ↦ .inl ⟨_, List.mem_singleton_self _, hq⟩) fun hq ↦ .inr (.inr (.inl hq))) [(472, M)] [] rfl rfl rfl
    (by simp) (fun _ h ↦ h)
  rw [List.append_nil] at h4
  exact ⟨h2.trans hpc.2, σ', P', C', N', ((h4.fadd v3).fadd v2).fadd v1, v4, ef.post.1.1,
    hr.imp (fun h ↦ ⟨h.1, h.2.1⟩) id⟩

/-- **One more probe**, when the first allocation is full. -/
theorem at226 (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) (h : Lp rt S σ0 R m0 8 σ P C N M st.data)
    (hpc : st.pc = Host.addrOf (k + 226)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.st.go0 (n := 1) c hp w226 hpc 230 (exL P C N M) [] [(0, 0, 8)] (hr0 h.st) ⟨fun st1 hf ↦ ?_, trivial⟩
  have h1 := h.leaf hf (d := 0) rfl rfl (by decide +kernel)
  refine Eventually.bind (probe c D h1.st h.le ((hf.hm.regs .rsi _ rfl).trans (eval_ptr (sz := 568) rfl 488)) hf.pc)
    fun st2 h2 ↦ ?_
  rcases h2 with ⟨h2, σ', P', C', N', h3, hle, hs, hr⟩ | h2
  swap
  · exact .done _ (.inr h2)
  have h13 : reg st2.data .r13 = reg m0 .rdi := (hs .r13 rfl).trans h1.r13
  have hN' : ∀ {ret : BitVec 64}, (Sym.load 0 504 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data ret) = N' :=
    h3.fl (o := 504) (by simp)
  have hC' : ∀ {ret : BitVec 64}, (Sym.load 0 488 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data ret) = C' :=
    h3.fl (o := 488) (by simp)
  have sub : ∀ q ∈ exW P' C' N', q ∈ exL P' C' N' M := fun q hq ↦ by
    simp only [exL, exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl <;> simp
  obtain ⟨t0, t1⟩ := Read.bit_test (env := wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec)
    (a := .reg .rax)
  -- After a probe that read something.
  have longer : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) = false →
      (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) = false →
      N.toNat < N'.toNat := fun g1 g2 ↦ by
    have g3 : (reg st2.data .rdx).toNat ≠ 0 := fun h ↦ ne64 g2 (BitVec.eq_of_toNat_eq h)
    rcases hr with ⟨-, h4⟩ | ⟨h4, -⟩
    · omega
    · exact absurd ((t1 h4).symm.trans (not_false g1)) (by decide)
  have head : ∀ {lf : Leaf} {st3 : MachineState}, Lf rt S 560 σ0 [] R (hd m0) m0 σ' (bufBlk P' C'.toNat)
      (exL P' C' N' M) [] (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) k [] st2.data lf
        st3 → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) →
      lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int)) → lf.S.reg .r13 = some (.reg .r13) →
      lf.S.reg .rbx = some (.load 0 488 8) → lf.S.reg .r14 = some (.load 0 504 8) →
      Lp rt S σ0 R m0 8 σ' P' C' N' M st3.data := fun hf h1 h2 h3 h4 h5 ↦
    ⟨hf.state 8 h1 h2, hle, h.hM, (hf.hm.regs .r13 _ h3).trans h13, (hf.hm.regs .rbx _ h4).trans hC',
      (hf.hm.regs .r14 _ h5).trans hN'⟩
  have room : ∀ {st3 : MachineState}, reg st3.data .rax = (Sym.bin .merge .W8 (.reg .rax) (.ite (.cmp .ult .W64
      (.bin .sub .W64 (.load 0 488 8) (.load 0 504 8)) (.lit 32)) (.lit 1) (.lit 0))).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) →
      (reg st3.data .rax).setWidth 8 = 0#8 → 32 ≤ C'.toNat - N'.toNat := fun {st3} g1 g2 ↦ by
    rw [g1] at g2
    have g3 := le64 (al_zero g2)
    rw [sub64, hC', hN', PerfCores.nsub hle] at g3
    exact g3
  have ini : ∀ {st3 : MachineState}, reg st3.data .rcx = (Sym.load 0 504 8).eval
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) → Ini C' st3.data := fun h1 ↦ by
    unfold Ini
    rw [h1, hN']
    exact hle
  have more' : N.toNat < N'.toNat → More rt S k σ0 R m0 N'.toNat := fun g σ P C N M st hn ↦ more σ P C N M st (by omega)
  refine h3.go0 (n := 1) c hp w230 h2 0 (exL P' C' N' M) [] [] (hr0 h3) ⟨fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_,
    fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
  · -- An error.
    refine at412 hp c D ((hf3.state 8 rfl rfl).sub sub fun _ h ↦ h) hle ((hf3.hm.regs .r13 _ rfl).trans h13)
      (fun _ ↦ ?_) hf3.pc
    rw [show reg st3.data .r14 = reg st2.data .rdx from hf3.hm.regs .r14 _ rfl]
    rcases hr with ⟨h4, -⟩ | ⟨-, h4, -⟩
    · have h5 := not_true hf3.hc.1
      exact absurd ((t0 h4).symm.trans h5) (by decide)
    · exact h4
  · -- The end of the file.
    refine at412 hp c D ((hf3.state 8 rfl rfl).sub sub fun _ h ↦ h) hle ((hf3.hm.regs .r13 _ rfl).trans h13)
      (fun h0 ↦ absurd ?_ h0) hf3.pc
    rw [show reg st3.data .r12 = 0#64 from hf3.hm.regs .r12 _ rfl]
    rfl
  · have hN := longer hf3.hc.2.2.1 hf3.hc.2.1
    exact at245 hp c D hi (more' hN) (head hf3 rfl rfl rfl rfl rfl) (ini (hf3.hm.regs .rcx _ rfl))
      (room (hf3.hm.regs .rax _ rfl)) hf3.pc
  · have hN := longer hf3.hc.2.2.2.1 hf3.hc.2.2.1
    exact more σ' P' C' N' M st3 hN (head hf3 rfl rfl rfl rfl rfl) (.inr hf3.pc)
  · have hN := longer hf3.hc.2.2.2.1 hf3.hc.2.2.1
    exact at245 hp c D hi (more' hN) (head hf3 rfl rfl rfl rfl rfl) (ini (hf3.hm.regs .rcx _ rfl))
      (room (hf3.hm.regs .rax _ rfl)) hf3.pc

/-! ## The rounds -/

theorem at216 (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (more : More rt S k σ0 R m0 N.toNat) (h : Lp rt S σ0 R m0 8 σ P C N M st.data) (hin : Ini C st.data)
    (hpc : st.pc = Host.addrOf (k + 216)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have room : ∀ {st1 : MachineState}, reg st1.data .rax = (Sym.bin .merge .W8 (.reg .rax) (.ite (.cmp .ult .W64
      (.bin .sub .W64 (.reg .rbx) (.reg .r14)) (.lit 32)) (.lit 1) (.lit 0))).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) →
      (reg st1.data .rax).setWidth 8 = 0#8 → 32 ≤ C.toNat - N.toNat := fun {st1} g1 g2 ↦ by
    rw [g1] at g2
    have g3 := le64 (al_zero g2)
    rw [sub64, show (Sym.reg .rbx).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) = C
      from h.rbx, show (Sym.reg .r14).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data
        (Host.addrOf (k + 0)).toBitVec) = N from h.r14, PerfCores.nsub h.le] at g3
    exact g3
  exact h.st.go0 (n := 1) c hp w216 hpc 0 (exL P C N M) [] [] (hr0 h.st)
    ⟨fun st1 hf ↦ at245 hp c D hi more (h.leaf hf rfl rfl (by decide +kernel)) (hin.of_reg (hf.hm.regs .rcx _ rfl))
        (room (hf.hm.regs .rax _ rfl)) hf.pc,
      fun st1 hf ↦ at245 hp c D hi more (h.leaf hf rfl rfl (by decide +kernel)) (hin.of_reg (hf.hm.regs .rcx _ rfl))
        (room (hf.hm.regs .rax _ rfl)) hf.pc,
      fun st1 hf ↦ at226 hp c D hi more (h.leaf hf rfl rfl (by decide +kernel)) hf.pc, trivial⟩

/-- **The rounds end**: each makes the `Vec` longer, and a block has fewer than `2 ^ 63` bytes. -/
theorem rounds (D : Deps rt S tb e s) {ki : Nat} (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) :
    ∀ μ σ P C N M (st : MachineState), 2 ^ 63 - N.toNat = μ → Lp rt S σ0 R m0 8 σ P C N M st.data →
      (st.pc = Host.addrOf (k + 216) ∧ Ini C st.data ∨ st.pc = Host.addrOf (k + 226)) →
        Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  intro μ
  induction μ using Nat.strongRecOn with
  | ind μ ih =>
  intro σ P C N M st hμ h hpc
  have hl := h.lt
  have more : More rt S k σ0 R m0 N.toNat := fun σ' P' C' N' M' st' hn h' hpc' ↦ by
    have hl' := h'.lt
    exact ih (2 ^ 63 - N'.toNat) (by omega) σ' P' C' N' M' st' rfl h' hpc'
  exact hpc.elim (fun h1 ↦ at216 hp c D hi more h h1.2 h1.1) (at226 hp c D hi more h)

end

end

end ProverAsm.Runtime.Topo.Inner.ReadFs
