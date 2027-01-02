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

theorem tr32 {n : Nat} (h : n < 2 ^ 32) : uop .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  show ext .W32 (low .W32 (low .W32 (BitVec.ofNat 64 n))) = _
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
  all_goals trace_state
  all_goals sorry

end

end ProverAsm.Bus.X64.Sort.SmallB
