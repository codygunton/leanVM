module

public import ProverAsm.Bus.X64.Sort.Sort8B.Fours
public import ProverAsm.Bus.X64.Sort.Sort8B.Ends
import ProverAsm.Heavy

/-!
# `sort8_stable<&LeafBlock>`

`sort8_fn`: eight words of the slice, a stable list, come sorted into eight words of the scratch; eight other words of the scratch are changed, the slice is not.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8B

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure02

public section

/-- Two sorted fours of a stable list. -/
theorem fours_srt {K : BitVec 64 → BitVec 64} {X X' T : Nat → BitVec 64} (h : Stb K ([X 0, X 1, X 2, X 3] ++ [X' 0, X' 1, X' 2, X' 3])) (h0 : T 0 = four K X 0) (h1 : T 1 = four K X 1) (h2 : T 2 = four K X 2) (h3 : T 3 = four K X 3)
    (h4 : T 4 = four K X' 0) (h5 : T 5 = four K X' 1) (h6 : T 6 = four K X' 2) (h7 : T 7 = four K X' 3) :
    Srt K (run T 0 4) ∧ Srt K (run T 4 4) ∧ Stb K (run T 0 4 ++ run T 4 4) ∧ (run T 0 4 ++ run T 4 4).Perm ([X 0, X 1, X 2, X 3] ++ [X' 0, X' 1, X' 2, X' 3]) := by
  have e1 : run T 0 4 = [four K X 0, four K X 1, four K X 2, four K X 3] := by rw [← h0, ← h1, ← h2, ← h3]; rfl
  have e2 : run T 4 4 = [four K X' 0, four K X' 1, four K X' 2, four K X' 3] := by rw [← h4, ← h5, ← h6, ← h7]; rfl
  obtain ⟨s1, s2, -⟩ := List.pairwise_append.mp h
  obtain ⟨p1, p2⟩ := four_srt s1
  obtain ⟨q1, q2⟩ := four_srt s2
  rw [e1, e2]
  exact ⟨p1, q1, stb_append h p2 q2 p1.stb q1.stb, p2.append q2⟩

variable [Host] {rt : Runtime} {k S : Nat} {Y : Ctx} {A : Abs} {lo d t : Nat} {Q : MachineState → Prop}

/-- **`sort8_stable`** of the slice's words `lo` to `lo + 8` into the scratch's from `d`, through those from `t`. -/
theorem sort8_fn (hp : Placed code k) {st : MachineState} (h : FnPre rt S Y A st.data) (hS : 72 ≤ S) {K : BitVec 64 → BitVec 64} (hK : ∀ p ∈ Y.P, A.M (.k p) = K p) (hv : lo + 8 ≤ Y.N) (hd : d + 8 ≤ Y.NB) (ht : t + 8 ≤ Y.NB) (hdt : d + 8 ≤ t ∨ t + 8 ≤ d)
    (hdi : A.r .rdi = Y.v + BitVec.ofNat 64 (8 * lo)) (hsi : A.r .rsi = Y.b + BitVec.ofNat 64 (8 * d)) (hdx : A.r .rdx = Y.b + BitVec.ofNat 64 (8 * t)) (hP : ∀ i < 8, A.M (.v (lo + i)) ∈ Y.P) (hst : Stb K (seg A.M .v lo 8)) (hpc : st.pc = Host.addrOf k)
    (cont : ∀ A' st', FnPost Y A A' st.data st' → Srt K (seg A'.M .b d 8) → (seg A'.M .b d 8).Perm (seg A.M .v lo 8) → (∀ i < Y.N, A'.M (.v i) = A.M (.v i)) → (∀ i < Y.NB, i < d ∨ d + 8 ≤ i → i < t ∨ t + 8 ≤ i → A'.M (.b i) = A.M (.b i)) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨hb, B, hR, br, bv, bb, bk, bg, -, bret⟩ := h.body (F := 72) (h1 := 0) (h2 := 0) (q := 80) hS (by decide) (by decide)
  have hY := hb.base.ok
  have efb : (Y.frame (A.r .rsp) 72 0 0 80).fb = A.r .rsp - 72#64 := rfl
  refine fours_walk (lo := lo) (t := t) hp hY rfl rfl rfl hv ht (fun i hi ↦ by rw [bv _ (by omega)]; exact hP i hi) (by rw [br, efb]; exact (BitVec.sub_add_cancel _ _).symm) ((br _).trans hdi) ((br _).trans hdx) hR (by rw [hpc, Nat.add_zero]) fun C st1 hR1 hpc1 hF ↦ ?_
  have ck : (fun p ↦ C.M (.k p)) = fun p ↦ B.M (.k p) := funext fun p ↦ hF.others _ (by simp) (by simp)
  have nx : ∀ i < 8, B.M (.v (lo + i)) = A.M (.v (lo + i)) := fun i hi ↦ bv _ (by omega)
  have memS : ∀ x ∈ seg A.M .v lo 8, x ∈ Y.P := fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hP i (List.mem_range.mp hi)
  have hKB : ∀ x ∈ seg A.M .v lo 8, B.M (.k x) = K x := fun x hx ↦ (bk x (memS x hx)).trans (hK x (memS x hx))
  have es : seg A.M .v lo 8 = [B.M (.v (lo + 0)), B.M (.v (lo + 1)), B.M (.v (lo + 2)), B.M (.v (lo + 3))] ++ [B.M (.v (lo + 4 + 0)), B.M (.v (lo + 4 + 1)), B.M (.v (lo + 4 + 2)), B.M (.v (lo + 4 + 3))] := by
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [nx 0 (by decide), nx 1 (by decide), nx 2 (by decide), nx 3 (by decide), nx 4 (by decide), nx 5 (by decide), nx 6 (by decide), nx 7 (by decide)]; rfl
  have hst' : Stb (fun p ↦ B.M (.k p)) (seg A.M .v lo 8) := stbK hKB hst
  rw [es] at hst'
  obtain ⟨s1, s2, s3, s4⟩ := fours_srt (T := fun i ↦ C.M (.b (t + i))) hst' hF.l0 hF.l1 hF.l2 hF.l3 hF.r0 hF.r1 hF.r2 hF.r3
  rw [← es] at s4
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := bidi (Nat.le_refl 4) (by decide) s3 s1 s2
  have hT : ∀ i < 8, C.M (.b (t + i)) ∈ Y.P := fun i hi ↦ memS _ (s4.subset (by
    rw [show run (fun i ↦ C.M (.b (t + i))) 0 4 ++ run (fun i ↦ C.M (.b (t + i))) 4 4 = (List.range 8).map fun i ↦ C.M (.b (t + i)) from rfl]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  refine ends_walk (d := d) (t := t) hp hY rfl rfl rfl hd ht hdt hT (by rw [ck]; omega) (by rw [hF.rsp, br, efb]) (by rw [hF.rdx, br]; exact hdx) (by rw [hF.dst, br]; exact hsi) hF.rax hF.rsi hF.r9 hF.rcx hR1 hpc1 fun D st2 hR2 hpc2 hE ↦ ?_
  rw [ck] at hE
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hE.saved
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hF.saved
  have rsp8 : D.r .rsp = A.r .rsp + 8#64 := by
    have := h.base.room
    rw [hE.rsp, efb]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨A', p1, p2, p3, p4⟩ := h.ret hR2 (hpc2.trans (by rw [hF.others _ (by simp) (fun o ho e ↦ by simp only [Loc.f.injEq] at e; omega)]; exact bret)) rsp8 fun r hr ↦ by
    cases r <;> first | cases hr | skip
    · rw [v6, w6, br]
    · rw [v1, w1, br]
    · rw [v5, w5, br]
    · rw [v4, w4, br]
    · rw [v3, w3, br]
    · rw [v2, w2, br]
  have eM : seg A'.M .b d 8 = (run (fun i ↦ C.M (.b (t + i))) 0 4).merge (run (fun i ↦ C.M (.b (t + i))) 4 4) (leK fun p ↦ B.M (.k p)) := seg_eq m3 fun i hi ↦ by
    have hi8 : i < 8 := by rw [m3] at hi; exact hi
    rw [p4 _ (show d + i < Y.NB by omega)]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi]
    rcases Nat.lt_or_ge i 4 with h4 | h4
    · rw [hE.front i h4]; exact (m4 i h4).symm
    · have e := hE.back (7 - i) (by omega)
      have e' := m5 (7 - i) (by omega)
      rw [show 7 - (7 - i) = i by omega] at e
      rw [show 4 + 4 - 1 - (7 - i) = i by omega] at e'
      rw [e, e']
  refine cont A' st2 p1 ?_ ?_ (fun i hi ↦ ?_) fun i hi h1 h2 ↦ ?_
  · rw [eM]; exact srtK (fun x hx ↦ (hKB x ((m2.trans s4).subset hx)).symm) m1
  · rw [eM]; exact m2.trans s4
  · rw [p2 i hi, hE.others _ (by simp) (by simp), hF.others _ (by simp) (by simp), bv i hi]
  · rw [p4 i hi, hE.others _ (fun j hj e ↦ by simp only [Loc.b.injEq] at e; omega) (by simp), hF.others _ (fun j hj e ↦ by simp only [Loc.b.injEq] at e; omega) (by simp), bb i hi]

end

#guard_axioms sort8_fn

end ProverAsm.Bus.X64.Sort.Sort8B
