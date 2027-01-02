module

public import ProverAsm.Bus.X64.Sort.SmallB.Insert
public import ProverAsm.Bus.X64.Sort.SmallB.Halves
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort: from the sorted first half to the epilogue

`rest_sorted`: at directive 595 the first half is sorted in the scratch and `p` words of the second are; the rest of the second is inserted, the halves are merged, and at 689 the words are sorted in the slice.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

sym_walk wT := run code jumpTargets [612, 631] 595 (S0 [])

/-- A number that fits 32 bits, cut to them. -/
theorem tr32 {n : Nat} (h : n < 2 ^ 32) : uop .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  show ext .W32 (low .W32 (BitVec.ofNat 64 n)) = _
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- What the small sort does to the cells: the `n` words of the slice from `lo` are sorted, the scratch's first `n + 16` and the frame's words below `48` may change. -/
structure Small (K : BitVec 64 → BitVec 64) (A D : Abs) (lo n : Nat) : Prop where
  srt : Srt K (seg D.M .v lo n)
  perm : (seg D.M .v lo n).Perm (seg A.M .v lo n)
  others : ∀ l, (∀ t < n, l ≠ .v (lo + t)) → (∀ t < n + 16, l ≠ .b t) → (∀ o < 48, l ≠ .f o) → D.M l = A.M l
  rsp : D.r .rsp = A.r .rsp

variable [Host] {k : Nat} {Z : Ctx} {A : Abs} {m : MachineData} {lo n p : Nat} {K : BitVec 64 → BitVec 64} {Q : MachineState → Prop}

/-- **From the sorted first half to the epilogue.** -/
theorem rest_sorted (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 104) (hh2 : Z.h2 = 0) (hq : 104 ≤ Z.q) (hn : 2 ≤ n) (hn2 : n ≤ 32) (hv : lo + n ≤ Z.N) (hb : n + 16 ≤ Z.NB) (hP : ∀ i < n, A.M (.v (lo + i)) ∈ Z.P) (hK : ∀ p ∈ Z.P, A.M (.k p) = K p)
    (hst : Stb K (seg A.M .v lo n)) (hsp : A.r .rsp = Z.fb + 8#64) (h15 : A.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo)) (h14 : A.r .r14 = BitVec.ofNat 64 n) (hbx : A.r .rbx = Z.b) (h12 : A.r .r12 = BitVec.ofNat 64 (n / 2)) (hdx : A.r .rdx = BitVec.ofNat 64 (n - n / 2))
    (hcx : A.r .rcx = BitVec.ofNat 64 p) (p0 : 0 < p) (pn : p ≤ n - n / 2) (s1 : Srt K (seg A.M .b 0 (n / 2))) (q1 : (seg A.M .b 0 (n / 2)).Perm (seg A.M .v lo (n / 2))) (s2 : Srt K (seg A.M .b (n / 2) p)) (q2 : (seg A.M .b (n / 2) p).Perm (seg A.M .v (lo + n / 2) p))
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 595)) (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Small K A D lo n → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs
  have hbs := hY.bs
  obtain ⟨h, eh⟩ : ∃ h, n / 2 = h := ⟨_, rfl⟩
  have es : seg A.M .v lo n = seg A.M .v lo h ++ seg A.M .v (lo + h) (n - h) := by conv => lhs; rw [show n = h + (n - h) by omega, seg_add]
  have mp : 8 * p < 2 ^ 32 := by omega
  -- from two sorted halves
  have fin : ∀ B st', Rel Z B m st'.data → st'.pc = Host.addrOf (k + 631) → (∀ l, (∀ t < n + 16, l ≠ .b t) → B.M l = A.M l) → (∀ r ∈ [Reg64.rsp, .rbx, .r14, .r15, .r12], B.r r = A.r r) → B.r .rax = Z.b + BitVec.ofNat 64 (8 * h) →
      Srt K (seg B.M .b 0 h) → (seg B.M .b 0 h).Perm (seg A.M .v lo h) → Srt K (seg B.M .b h (n - h)) → (seg B.M .b h (n - h)).Perm (seg A.M .v (lo + h) (n - h)) → Eventually (step1 Host.exe) Q st' := by
    intro B st' hR2 hpc2 ho hr hax t1 t2 t3 t4
    have hp2 := t2.append t4
    rw [← es] at hp2
    have hstb : Stb K (seg B.M .b 0 h ++ seg B.M .b h (n - h)) := by rw [es] at hst; exact stb_append hst t2 t4 t1.stb t3.stb
    refine halves_merged (K := K) (lo := lo) (n := n) hp hY hF hh2 hq hn hv (by omega) (fun i hi ↦ ?_) (fun p hp ↦ (ho _ (by simp)).trans (hK p hp)) ((hr _ (by simp)).trans hsp) ((hr _ (by simp)).trans h15) ((hr _ (by simp)).trans h14) ((hr _ (by simp)).trans hbx)
      (by rw [eh]; exact hax) ((hr _ (by simp)).trans h12) (by rw [eh]; exact hstb) (by rw [eh]; exact t1) (by rw [eh]; exact t3) hR2 hpc2 fun D st2 hR3 hpc3 d1 d2 d3 d4 ↦ ?_
    · have : B.M (.b i) ∈ seg B.M .b 0 h ++ seg B.M .b h (n - h) := by
        rw [List.mem_append]
        rcases Nat.lt_or_ge i h with h1 | h1
        · exact .inl (List.mem_map.mpr ⟨i, List.mem_range.mpr h1, by rw [Nat.zero_add]⟩)
        · exact .inr (List.mem_map.mpr ⟨i - h, List.mem_range.mpr (by omega), by rw [show h + (i - h) = i by omega]⟩)
      obtain ⟨t, ht, e⟩ := List.mem_map.mp (hp2.subset this)
      rw [← e]; exact hP t (List.mem_range.mp ht)
    · rw [eh] at d2
      exact cont D st2 hR3 hpc3 ⟨d1, d2.trans hp2, fun l h1 h2 h3 ↦ (d3 l h1 (h3 8 (by decide)) (h3 16 (by decide)) (h3 24 (by decide))).trans (ho l h2), (d4 _ (by simp [keepM])).trans (hr _ (by simp))⟩
  rw [eh] at h12 hdx pn s1 q1 s2 q2
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := []) hp wT (by decide +kernel) hY rfl (hR.ret _) hpc trivial trivial trivial ?_
  refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
  all_goals
    cells [Abs.ret, hcx, hdx, BitVec.toNat_ofNat] at hc2
    generalize hB : Cells.next _ _ _ = B at hR2
    have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
    have br : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r15, .r12, .rdx, .rcx], B.r r = A.r r := fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    have bax : B.r .rax = Z.b + BitVec.ofNat 64 (8 * h) := by rw [← hB]; states; cells [Abs.ret, hbx, h12]; adr
    have bs : ∀ mk a n, seg B.M mk a n = seg A.M mk a n := fun mk a n ↦ List.map_congr_left fun i _ ↦ bM _
  · obtain rfl : p = n - h := by omega
    refine fin B st' hR2 hs2 (fun l _ ↦ bM l) (fun r hr ↦ br r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) bax ?_ ?_ ?_ ?_ <;> rw [bs]
    · exact s1
    · exact q1
    · exact s2
    · exact q2
  · have c : Loop2 Z K B (lo + h) h (n - h) := by
      refine ⟨by omega, by omega, ?_, bax, (br _ (by simp)).trans hdx, fun i hi ↦ ?_, fun p hp ↦ (bM _).trans (hK p hp), ?_⟩
      · rw [← hB]; states; cells [Abs.ret, h15, h12]; adr
      · rw [bM, Nat.add_assoc]; exact hP _ (by omega)
      · rw [bs]; rw [es] at hst; exact (List.pairwise_append.mp hst).2.1
    refine loop2 hp hY c (fun C st2 g hR3 hpc3 ↦ ?_) _ p B st' rfl p0 (by omega) ⟨by rw [bs]; exact s2, by rw [bs, bs]; exact q2, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ ((br _ (by simp)).trans hcx) (by rw [← hB]; states; cells [Abs.ret, hcx]; rw [show BitVec.ofNat 64 p * 8#64 = BitVec.ofNat 64 (8 * p) by adr, tr32 mp]) hR2 hs2
    have o0 : ∀ i < h, C.M (.b (0 + i)) = A.M (.b (0 + i)) := fun i hi ↦ (g.others _ fun t _ ↦ by simp only [ne_eq, Loc.b.injEq]; omega).trans (bM _)
    have e0 : seg C.M .b 0 h = seg A.M .b 0 h := seg_congr o0
    have gp := g.perm
    rw [bs] at gp
    refine fin C st2 hR3 hpc3 (fun l hl ↦ (g.others l fun t ht ↦ hl _ (by omega)).trans (bM l)) (fun r hr ↦ (g.regs r ?_).trans (br r ?_)) ((g.regs _ (by simp [vol2])).trans bax) (by rw [e0]; exact s1) (by rw [e0]; exact q1) g.srt gp
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [vol2]

/-- **From `p` sorted words in each half to the epilogue**: at the first insertion loop (576), or past it when the first half is done (595). -/
theorem halves_sorted (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 104) (hh2 : Z.h2 = 0) (hq : 104 ≤ Z.q) (hn : 2 ≤ n) (hn2 : n ≤ 32) (hv : lo + n ≤ Z.N) (hb : n + 16 ≤ Z.NB) (hP : ∀ i < n, A.M (.v (lo + i)) ∈ Z.P) (hK : ∀ p ∈ Z.P, A.M (.k p) = K p)
    (hst : Stb K (seg A.M .v lo n)) (hsp : A.r .rsp = Z.fb + 8#64) (h15 : A.r .r15 = Z.v + BitVec.ofNat 64 (8 * lo)) (h14 : A.r .r14 = BitVec.ofNat 64 n) (hbx : A.r .rbx = Z.b) (h12 : A.r .r12 = BitVec.ofNat 64 (n / 2)) (hdx : A.r .rdx = BitVec.ofNat 64 (n - n / 2))
    (hcx : A.r .rcx = BitVec.ofNat 64 p) (p0 : 0 < p) (pn : p ≤ n - n / 2) (s1 : Srt K (seg A.M .b 0 p)) (q1 : (seg A.M .b 0 p).Perm (seg A.M .v lo p)) (s2 : Srt K (seg A.M .b (n / 2) p)) (q2 : (seg A.M .b (n / 2) p).Perm (seg A.M .v (lo + n / 2) p))
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : p = n / 2 ∧ st.pc = Host.addrOf (k + 595) ∨ p < n / 2 ∧ st.pc = Host.addrOf (k + 576) ∧ A.r .rsi = BitVec.ofNat 64 p ∧ A.r .rax = BitVec.ofNat 64 (8 * p))
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Small K A D lo n → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  rcases hpc with ⟨e, hpc⟩ | ⟨e, hpc, e1, e2⟩
  · rw [e] at s1 q1
    exact rest_sorted hp hY hF hh2 hq hn hn2 hv hb hP hK hst hsp h15 h14 hbx h12 hdx hcx p0 pn s1 q1 s2 q2 hR hpc cont
  · have c : Loop1 Z K A lo 0 (n / 2) := by
      refine ⟨by omega, by omega, h15, hbx.trans (BitVec.add_zero _).symm, h12, fun i hi ↦ hP i (by omega), hK, ?_⟩
      rw [show n = n / 2 + (n - n / 2) by omega, seg_add] at hst; exact (List.pairwise_append.mp hst).1
    refine loop1 hp hY c (fun C st2 g hR3 hpc3 ↦ ?_) _ p A st rfl p0 e ⟨s1, q1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ e1 e2 hR hpc
    have cv : ∀ i, C.M (.v i) = A.M (.v i) := fun i ↦ g.others _ (by simp)
    have sv : ∀ a n, seg C.M .v a n = seg A.M .v a n := fun a n ↦ List.map_congr_left fun i _ ↦ cv _
    have sb : seg C.M .b (n / 2) p = seg A.M .b (n / 2) p := seg_congr fun i _ ↦ g.others _ fun t _ ↦ by simp only [ne_eq, Loc.b.injEq]; omega
    have gr : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r15, .r12, .rdx, .rcx], C.r r = A.r r := fun r hr ↦ g.regs r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [vol1])
    refine rest_sorted hp hY hF hh2 hq hn hn2 hv hb (fun i hi ↦ by rw [cv]; exact hP i hi) (fun p hp ↦ (g.others _ (by simp)).trans (hK p hp)) (by rw [sv]; exact hst) ((gr _ (by simp)).trans hsp) ((gr _ (by simp)).trans h15) ((gr _ (by simp)).trans h14) ((gr _ (by simp)).trans hbx)
      ((gr _ (by simp)).trans h12) ((gr _ (by simp)).trans hdx) ((gr _ (by simp)).trans hcx) p0 pn g.srt (by rw [sv]; exact g.perm) (by rw [sb]; exact s2) (by rw [sb, sv]; exact q2) hR3 hpc3 fun D st3 hR4 hpc4 d ↦ ?_
    exact cont D st3 hR4 hpc4 ⟨d.srt, by rw [← sv]; exact d.perm, fun l h1 h2 h3 ↦ (d.others l h1 h2 h3).trans (g.others l fun t ht ↦ by rw [Nat.zero_add]; exact h2 t (by omega)), d.rsp.trans (gr _ (by simp))⟩

end

#guard_axioms halves_sorted
#guard_axioms rest_sorted

end ProverAsm.Bus.X64.Sort.SmallB
