module

public import ProverAsm.Bus.X64.Sort.DriftB.Two
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import ProverAsm.Bus.X64.Sort.DriftB.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the next run goes on the stack

`SC`: while the next run, from word `q` on, is sought. `SS`: at the head of the outer loop (64). `FS`: after it (419), one run of all words. `next_run`: from a run found (221), the merges, the push, and either the head again with the run before it, or the end.
`short_run`: a part without a long run (73) gives a run of its own: in the eager mode sorted by `quicksort`, in the lazy one unsorted.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

@[expose] public section

/-- **At the head** (64): the runs up to word `q`. -/
structure SS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q c : Nat) : Prop extends DB Z K A0 A lo n g, Cur K E A lo n s q c where
  qn : q ≤ n
  s0 : s = 0 → q = 0
  rbx : A.r .rbx = Z.b
  r11 : A.r .r11 = BitVec.ofNat 64 Z.NB
  r14 : A.r .r14 = BitVec.ofNat 64 c
  r9 : A.r .r9 = BitVec.ofNat 64 s
  r13 : A.r .r13 = BitVec.ofNat 64 q

/-- **While the next run is sought.** -/
structure SC [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q c : Nat) : Prop extends SS Z K E A0 A lo n g s q c where
  lt : q < n
  f8 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * (lo + q))

/-- **After the loop** (419): all words are one run. -/
structure FS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g c : Nat) : Prop extends DB Z K A0 A lo n g where
  run : RunOk K E A lo c
  all : c / 2 = n
  rbx : A.r .rbx = Z.b
  r11 : A.r .r11 = BitVec.ofNat 64 Z.NB
  r14 : A.r .r14 = BitVec.ofNat 64 c

end

public section

sym_walk w64 := run code jumpTargets [73, 101, 261, 408] 64 (S0 rsL)
sym_walk w73 := run code jumpTargets [221] 73 (S0 rsL)
sym_walk w89 := run code jumpTargets [219] 89 (S0 rsL)
sym_walk w219 := run code jumpTargets [221] 219 (S0 [])
sym_walk w221 := run code jumpTargets [261, 408] 221 (S0 rsL)
sym_walk w408 := run code jumpTargets [64, 419] 408 (S0 rsP)

variable [Host] {rt : Runtime} {k S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {E : Bool} {A0 A B D : Abs} {m : MachineData} {R : BitVec 64} {lo n g s q c nc l : Nat} {Q : MachineState → Prop}

omit [Host] in
/-- The same after a step that leaves these cells and registers alone, the slice's words from `q` on apart. -/
theorem SS.of [Kraken.Labels] (h : SS Z K E A0 A lo n g s q c) (hF : DFrame Z) (hn : n ≤ 256) (hl : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → (∀ o ≤ 8, l ≠ .f o) → B.M l = A.M l) (hr : ∀ r ∈ [Reg64.rsp, .rbx, .r11, .r14, .r9, .r13], B.r r = A.r r)
    (hv : VIn Z.N K A0 B lo n) (ho : ∀ i < lo + q, B.M (.v i) = A.M (.v i)) : SS Z K E A0 B lo n g s q c := by
  have qn := h.qn
  have sb := h.st.le
  have le := h.le
  exact { h.toDB.step (fun l h3 h4 h5 h6 ↦ hl l h6 (fun i e ↦ by subst e; cases h3) (fun i e ↦ by subst e; cases h3) (fun o ho e ↦ by subst e; revert h3; simp only [Fx, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)) hF ((hr _ (by simp)).trans h.rsp) hv with
    run := h.run.congr fun i h1 h2 ↦ ho i (by omega)
    le := h.le, ge := h.ge
    st := h.st.congr (fun i hi ↦ hl _ (stk_ok hF (by omega)) (by simp) (by simp) fun o ho ↦ by simp only [ne_eq, Loc.f.injEq]; omega) fun i h1 h2 ↦ ho i (by omega)
    qn := h.qn, s0 := h.s0, rbx := (hr _ (by simp)).trans h.rbx, r11 := (hr _ (by simp)).trans h.r11, r14 := (hr _ (by simp)).trans h.r14, r9 := (hr _ (by simp)).trans h.r9, r13 := (hr _ (by simp)).trans h.r13 }

set_option maxHeartbeats 2000000 in
/-- **The push** (408): the head again, or the end. -/
theorem push_run (e : Env0 rt k S Sc Z R m E lo n g) (h : PS Z K E A0 A lo n g s q c nc) (ncb : nc < 2 ^ 20) (hs1 : 1 ≤ s ∨ q < n) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 408))
    (c1 : ∀ B st', q < n → SS Z K E A0 B lo n g (s + 1) (q + nc / 2) nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 64) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ B st', FS Z K E A0 B lo n g c → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 419) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have qn := h.qn; have sb := h.st.le; have hle := h.le; have hge := h.ge
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .f (208 + 8 * s), .f1 (142 + s)]) e.hp w408 (by decide +kernel) e.hb.base.ok rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsP, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsP, rsL, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rsP, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, h.rsp, h.r9]
    all_goals adi
  · have nx := h.nx
    refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, h.f40, h.r13, BitVec.toNat_ofNat] at hc2
      rw [ofN_inj (by omega) (by omega)] at hc2
      generalize hB : Cells.next _ _ _ = B at hR2
      have bM : ∀ l, l ≠ .f (208 + 8 * s) → (∀ o, l ≠ .f1 o) → B.M l = A.M l := fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, h1, h2]
      have bs : B.M (.f (208 + 8 * s)) = BitVec.ofNat 64 c := by rw [← hB]; states; cells [Abs.ret, h.r14]
      have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l h1 h2 h3 h4 ↦ bM l (fun e ↦ by subst e; have := (h2 _ rfl).1; revert h1; simp only [Fx, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega) (fun o e ↦ by subst e; cases h1)) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bM _ (by simp) (by simp))
      have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
      have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
    · have e1 : q = n := by omega
      obtain rfl : s = 1 := h.sn e1
      obtain ⟨w, -, -, w3, -, w5⟩ := h.st
      have w5 : q - c / 2 - w / 2 = 0 := w5
      have w3 : w / 2 = 0 := w3.elim (fun h ↦ h.2) fun h ↦ absurd h.1 (by decide)
      refine c2 B st' ⟨bdb, ?_, by omega, b0, b1, by rw [← hB]; states; cells [Abs.ret, h.r14]⟩ hR2 hs2
      have := h.run
      rw [show lo + (q - c / 2) = lo by omega] at this
      exact this.congr fun i _ _ ↦ bM _ (by simp) (by simp)
    · have e1 : q < n := by omega
      obtain ⟨n1, n2, n3, n4⟩ := nx e1
      have shr1 : bop .shr .W64 (BitVec.ofNat 64 nc) 1#64 = BitVec.ofNat 64 (nc / 2) := shr_nat (j := 1) (by omega) (by decide)
      refine c1 B st' e1 { bdb with
        run := by rw [show q + nc / 2 - nc / 2 = q by omega]; exact n1.congr fun i _ _ ↦ bM _ (by simp) (by simp)
        le := by omega, ge := by omega
        st := by rw [show q + nc / 2 - nc / 2 = q by omega]; exact h.st.push hle (by omega) h.run bs (fun i hi ↦ bM _ (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp)) fun i _ _ ↦ bM _ (by simp) (by simp)
        qn := n3, s0 := by omega, rbx := b0, r11 := b1, r14 := by rw [← hB]; states; cells [Abs.ret, h.r8]
        r9 := by rw [← hB]; states; cells [Abs.ret, h.r9]; adr
        r13 := by rw [← hB]; states; cells [Abs.ret, h.r13, h.r8, shr1]; adr } hR2 hs2

end

end ProverAsm.Bus.X64.Sort.DriftB
