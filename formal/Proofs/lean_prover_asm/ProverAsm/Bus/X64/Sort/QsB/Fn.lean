module

public import ProverAsm.Bus.X64.Sort.QsB.Loop
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>` sorts

`qs_fn`: at most 256 words, with a limit of at most 16. A turn of the loop calls `quicksort` with a smaller limit, 96 bytes lower.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB ProverAsm.Bus.X64.Sort.Med3B
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

sym_walk w42 := run code jumpTargets [45] 42 (S0 [])

variable [Host] {rt : Runtime} {k k8 S Sb L : Nat}

set_option maxHeartbeats 4000000 in
/-- One level of the recursion. -/
theorem qs_step (hp : Placed code k) (hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8) (hcp : MemcpySpec rt S) (hm : MedAt rt S (8 ^ 2)) (hd : DrAt rt S true) (hS : 72 ≤ S) (hL : L ≤ 16) (hq : 0 < L → QsAt rt S 256 (L - 1)) : QsAt rt (S + 96) 256 L := by
  intro Y A K lo n st Q h a hpc cont
  have hv := a.hv; have hNB := a.hb; have hN := a.hN
  refine enter hp h (by omega) a.rsi (by omega) hpc fun B st1 hb hR e hw ↦ ?_
  have hsp : B.r .rsp = (qY Y A 104).fb + 8#64 := by rw [e.rsp]; show _ = A.r .rsp - 96#64 + 8#64; adi
  have es : seg B.M .v lo n = seg A.M .v lo n := seg_congr fun i hi ↦ e.v _ (by omega)
  have bP : ∀ i < n, B.M (.v (lo + i)) ∈ (qY Y A 104).P := fun i hi ↦ by rw [e.v _ (by omega)]; exact a.hP i hi
  -- the epilogue
  have out : ∀ (D : Abs) (st2 : MachineState), Rel (qY Y A 104) D st.data st2.data → st2.pc = Host.addrOf (k + 689) → D.r .rsp = B.r .rsp → (∀ o, 48 ≤ o → o ≤ 96 → o % 8 = 0 → D.M (.f o) = B.M (.f o)) → D.M .g = B.M .g → (∀ p ∈ Y.P, D.M (.k p) = B.M (.k p)) →
      (∀ i < Y.N, i < lo ∨ lo + n ≤ i → D.M (.v i) = B.M (.v i)) → (seg D.M .v lo n).Perm (seg B.M .v lo n) → Srt K (seg D.M .v lo n) → Eventually (step1 Host.exe) Q st2 := fun D st2 hR2 hpc2 dsp gf gg gk gv perm srt ↦ by
    refine leave hp h hb ⟨dsp.trans e.rsp, ?_, gg.trans e.g, fun p hp ↦ (gk p hp).trans (e.k p hp)⟩ (by rw [gf 96 (by decide) (by decide) rfl]; exact e.ret) hR2 hpc2 fun A' st3 p p1 ↦ ?_
    · rw [gf 88 (by decide) (by decide) rfl, gf 80 (by decide) (by decide) rfl, gf 72 (by decide) (by decide) rfl, gf 64 (by decide) (by decide) rfl, gf 56 (by decide) (by decide) rfl, gf 48 (by decide) (by decide) rfl]; exact e.saved
    · have ed : seg A'.M .v lo n = seg D.M .v lo n := seg_congr fun i hi ↦ p1 _ (by omega)
      exact cont A' st3 p ⟨by rw [ed]; exact srt, by rw [ed, ← es]; exact perm, fun i hi h1 ↦ by rw [p1 i hi, gv i hi h1, e.v i hi]⟩
  rcases hw with ⟨hn, hpc1, h15⟩ | ⟨hn, hpc1, h12, hbp⟩
  · have c : SmallPre (qY Y A 104) K B lo n := ⟨hn, a.hv, a.hb, bP, fun p hp ↦ (e.k p hp).trans (a.hK p hp), by rw [es]; exact a.hst, hsp, h15.trans a.rdi, e.r14.trans a.rsi, e.rbx.trans a.rdx, e.g⟩
    refine small_sorted hp hp8 hb (by omega) rfl (Nat.le_refl _) c hR hpc1 fun D st2 hR2 hpc2 g ↦ ?_
    exact out D st2 hR2 hpc2 g.rsp (fun o h1 h2 h3 ↦ g.others _ ⟨h3, by show o + 8 * 1 ≤ 96 + 8; omega, .inr (Nat.zero_le _), .inl (by show o + 8 * 1 ≤ 104; omega)⟩ (by simp) (by simp) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp))
      (g.others .g rfl (by simp) (by simp) (by simp) (by simp)) (fun p hp ↦ g.others (.k p) ⟨rfl, hp⟩ (by simp) (by simp) (by simp) (by simp)) (fun i hi h1 ↦ g.others (.v i) hi (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp)) g.perm g.srt
  · -- the loop, with the limit's four bytes as a cell
    obtain ⟨B1, e1, e2, e3⟩ := hR.requ hb 16
    have hb1 := hb.requ 16
    have hY1 := hb1.base.ok
    obtain ⟨li, l1, l2⟩ := a.lim
    have vv : ∀ i < Y.N, B1.M (.v i) = B.M (.v i) := fun i hi ↦ e3 (.v i) rfl hi
    have E : QE rt k k8 (S + 96) S ((qY Y A 104).requ 16) (A.r .rsp) st.data L := ⟨hp, hp8, hb1, ⟨rfl, rfl, rfl⟩, rfl, hcp, hm, hd, hq, Nat.le_refl _, by omega, hL⟩
    refine go (ri := 0) (A := B1.ret (k + 0)) (ls := []) hp w42 (by decide +kernel) hY1 rfl (e1.ret _) hpc1 trivial trivial trivial ?_
    refine ⟨fun st2 hR2 _ hs2 ↦ ?_, trivial⟩
    generalize hC : Cells.next _ _ _ = C at hR2
    have cM : ∀ x, C.M x = B1.M x := fun x ↦ by rw [← hC]; states; cells [Abs.ret]
    have cs : seg C.M .v lo n = seg B.M .v lo n := seg_congr fun i hi ↦ (cM _).trans (vv _ (by omega))
    have okf : ∀ o, o % 8 = 0 → o ≤ 96 → (qY Y A 104).OkR (.f o) 1 := fun o h1 h2 ↦ ⟨h1, by show o + 8 * 1 ≤ 96 + 8; omega, .inr (Nat.zero_le _), .inl (by show o + 8 * 1 ≤ 104; omega)⟩
    have okg : ∀ o, o % 8 = 0 → o ≤ 8 ∨ 24 ≤ o ∧ o ≤ 96 → ((qY Y A 104).requ 16).OkR (.f o) 1 := fun o h1 h2 ↦ ⟨h1, by show o + 8 * 1 ≤ 96 + 8; omega, .inr (Nat.zero_le _), by show o + 8 * 1 ≤ 16 ∨ 16 + 4 ≤ o; omega⟩
    have cb : ∀ x, x.sz = 8 → (qY Y A 104).OkR x 1 → C.M x = B.M x := fun x h1 h2 ↦ (cM x).trans (e3 x h1 h2)
    have cv : ∀ i < n, C.M (.v (lo + i)) = B.M (.v (lo + i)) := fun i hi ↦ cb _ rfl (show lo + i + 1 ≤ Y.N by omega)
    have ls : LS ((qY Y A 104).requ 16) K C lo n li := by
      refine ⟨by omega, a.hN, a.hv, a.hb, fun i hi ↦ by rw [cv i hi]; exact bP i hi, fun p hp ↦ ((cb (.k p) rfl ⟨rfl, hp⟩).trans (e.k p hp)).trans (a.hK p hp), by rw [cs, es]; exact a.hst, (cb .g rfl rfl).trans e.g, ?_, ?_, ?_, ?_, ?_, ((cb (.f 8) rfl (okf 8 rfl (by decide))).trans e.f8).trans a.rcx, ?_⟩
      · rw [← hC]; states; cells [Abs.ret, e2]; exact hsp
      · rw [← hC]; states; cells [Abs.ret, e2]; exact e.rbx.trans a.rdx
      · rw [← hC]; states; cells [Abs.ret, e2]; exact h12.trans a.rdi
      · rw [← hC]; states; cells [Abs.ret, e2]; exact e.r14.trans a.rsi
      · rw [← hC]; states; cells [Abs.ret, e2]; exact hbp.trans l2
      · rw [(cb (.f 24) rfl (okf 24 rfl (by decide))).trans e.f24]
        rcases a.anc with h1 | ⟨h1, h2, h3, h4, h5⟩
        · exact .inl h1
        · have ea : C.M .a = A.M .a := (cb .a rfl ⟨rfl, h1⟩).trans (e.a h1)
          exact .inr ⟨h1, h2, by rw [h2] at h3; exact h3, by rw [ea]; exact h4, fun i hi ↦ by rw [ea, cv i hi, e.v _ (by omega)]; exact h5 i hi⟩
    refine turn E li l1 K C lo n st2 Q ls hR2 hs2 fun D st3 hR3 hpc3 ch srt dsp ↦ ?_
    obtain ⟨D1, f1, f2, f3⟩ := hR3.requ hb1 104
    have dv : ∀ i < Y.N, D1.M (.v i) = D.M (.v i) := fun i hi ↦ f3 (.v i) rfl hi
    have ds : seg D1.M .v lo n = seg D.M .v lo n := seg_congr fun i hi ↦ dv _ (by omega)
    refine out D1 st3 f1 hpc3 ?_ (fun o h1 h2 h3 ↦ ?_) ?_ (fun p hp ↦ ?_) (fun i hi h1 ↦ ?_) (by rw [ds, ← cs]; exact ch.perm) (by rw [ds]; exact srt)
    · rw [f2, dsp, ← hC]; states; cells [Abs.ret, e2]
    · rw [f3 (.f o) rfl (okg o h3 (.inr ⟨by omega, h2⟩)), ch.others (.f o) (okg o h3 (.inr ⟨by omega, h2⟩)) (by simp) (by simp) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp), cb (.f o) rfl (okf o h3 h2)]
    · rw [f3 .g rfl rfl, ch.others .g rfl (by simp) (by simp) (by simp) (by simp), cb .g rfl rfl]
    · rw [f3 (.k p) rfl ⟨rfl, hp⟩, ch.others (.k p) ⟨rfl, hp⟩ (by simp) (by simp) (by simp) (by simp), cb (.k p) rfl ⟨rfl, hp⟩]
    · rw [dv i hi, ch.others (.v i) hi (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp), cb (.v i) rfl hi]

/-- **`quicksort` sorts** at most 256 words with a limit of at most `L ≤ 16`, in `Sb + 96 * (L + 1)` bytes of stack. -/
theorem qs_fn (hp : Placed code k) (hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8) (hcp : ∀ S, Sb ≤ S → MemcpySpec rt S) (hm : ∀ S, Sb ≤ S → MedAt rt S (8 ^ 2)) (hd : ∀ S, Sb ≤ S → DrAt rt S true) (hSb : 72 ≤ Sb) :
    ∀ L ≤ 16, QsAt rt (Sb + 96 * (L + 1)) 256 L := by
  intro L
  induction L with
  | zero => exact fun _ ↦ qs_step hp hp8 (hcp Sb (Nat.le_refl _)) (hm Sb (Nat.le_refl _)) (hd Sb (Nat.le_refl _)) hSb (by decide) fun h ↦ absurd h (Nat.lt_irrefl 0)
  | succ L ih =>
    intro hL
    have := qs_step hp hp8 (hcp (Sb + 96 * (L + 1)) (by omega)) (hm (Sb + 96 * (L + 1)) (by omega)) (hd (Sb + 96 * (L + 1)) (by omega)) (by omega) hL fun _ ↦ ih (by omega)
    exact this

#guard_axioms qs_fn

end

end ProverAsm.Bus.X64.Sort.QsB
