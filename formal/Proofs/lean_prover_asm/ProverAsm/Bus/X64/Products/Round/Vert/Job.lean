module

public import ProverAsm.Bus.X64.Products.Round.Vert.Claims
public import ProverAsm.Bus.X64.Products.Round.Vert.Env
public import ProverAsm.Bus.X64.Products.Round.Sites
public import ProverAsm.Bus.X64.Products.Two.Job
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.SiteEntry
import ProverAsm.Heavy

/-!
# The vertical fold on more threads: the job's memory

`job_good`: the job's memory at the dispatch. `job_byte`: the claims of the dispatch may use its bytes.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Round.Disp
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Products.Two (jobRo)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The words of the frame that the trampoline reads. -/
structure ViewAt (m0 : MachineData) (qs : BitVec 64) (T : Nat) (m : MachineData) : Prop where
  data : FW m0 m 1680 (gf m0 672).toNat ∧ FW m0 m 1688 (gf m0 2448).toNat
  slots : FW m0 m 672 qs.toNat ∧ FW m0 m 680 1 ∧ FW m0 m 688 T
  rc : FW m0 m 2448 (gf m0 2128).toNat

/-- The pieces of the frame that the job reads. -/
def jobFr : List (Nat × Nat) := [(1680, 16), (672, 24), (2448, 8)] ++ foldF 2128

end

public section

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T f : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 m s : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own B bo : List (BitVec 64 × Nat)} {qs x : BitVec 64} {Out : BitVec 64 → Prop}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m)
include H h

/-- **The job's bytes besides the file's are the function's own**: in its frame, at none of the words that the site writes, or in a held block. -/
theorem job_mine (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hbo : ∀ b ∈ bo, b ∈ own) (hO : ∀ x, Out x → ∃ b ∈ bo, InRange b.1 b.2 x) (hq : (qs, 384 * T) ∈ own) (hh : ∀ b ∈ B, b ∈ own) (hx : (foldView m0 qs T).Slots x ∨ (∃ w ∈ (foldView m0 qs T).words, InRange w.1 8 x) ∨ TaskIn m0 B (foldF 2128) x ∨ Out x) :
    Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW verticalSite (gf m0 0) x := by
  have h1 := H.rsp
  have h3 := H.depth
  have h4 := H.room
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have frw : FrW verticalSite (gf m0 0) x → ∃ r ∈ verticalSite.frW, (gf m0 0).toNat + r.1 ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat + r.1 + r.2 := fun ⟨r, hr, hin⟩ ↦ by
    have hb := (by decide : ∀ r ∈ verticalSite.frW, r.1 + r.2 ≤ 3072) r hr
    have e : (gf m0 0 + BitVec.ofNat 64 r.1).toNat = (gf m0 0).toNat + r.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    exact ⟨r, hr, hin⟩
  have blk : ∀ b ∈ own, InRange b.1 b.2 x → Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW verticalSite (gf m0 0) x := fun b hb hin ↦ by
    have hs := h.own_stk H hb hin
    refine ⟨.inr (.inr ⟨b, hb, hin⟩), fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact hs (H.stkR.mpr (by omega))
    · obtain ⟨r, hr, a1, a2⟩ := frw hx
      have hb := (by decide : ∀ r ∈ verticalSite.frW, r.1 + r.2 ≤ 3072) r hr
      exact hs (H.stkR.mpr (by omega))
  have fr : (∃ r ∈ jobFr, InRange (gf m0 r.1) r.2 x) → Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW verticalSite (gf m0 0) x := fun ⟨r, hr, hin⟩ ↦ by
    obtain ⟨b1, b2⟩ := (by decide : ∀ r ∈ jobFr, r.1 + r.2 ≤ 3072 ∧ ∀ r' ∈ verticalSite.frW, r'.1 + r'.2 ≤ r.1) r hr
    obtain ⟨i, hi, rfl, i1, i2⟩ := gf_in hin b1
    have e := H.gf_nat (o := i) (by omega)
    refine ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩, fun hx ↦ by omega, fun hx ↦ ?_⟩
    · have := (H.pushes (by omega)).mp hx
      omega
    · obtain ⟨r', hr', a1, a2⟩ := frw hx
      have := b2 r' hr'
      omega
  have sub : ∀ {o z n : Nat}, InRange (gf m0 (o + z)) 8 x → z + 8 ≤ n → InRange (gf m0 o) n x := fun {o z n} hin hz ↦ by
    obtain ⟨hin⟩ : Nonempty (InRange (off (gf m0 o) z) 8 x) := ⟨by rw [off, ← gf_add]; exact hin⟩
    have h1 : (x - off (gf m0 o) z).toNat < 8 := hin
    have e : x = gf m0 o + BitVec.ofNat 64 (z + (x - off (gf m0 o) z).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  rcases hx with hx | ⟨w, hw, hx⟩ | (⟨b, hb, hx⟩ | ⟨r, hr, hx⟩) | hx
  · exact blk _ hq hx
  · simp only [SlotView.words, foldView, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr ⟨(1680, 16), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(1680, 16), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(672, 24), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(672, 24), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(672, 24), by decide, sub (z := 16) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(2448, 8), by decide, hx⟩
  · exact blk b (hh b hb) hx
  · exact fr ⟨r, List.mem_append_right _ hr, hx⟩
  · obtain ⟨b, hb, hx⟩ := hO x hx
    exact blk b (hbo b hb) hx


/-- **The job's memory** at a state `s` that differs from the cut `m` in `IN_TASK` alone. -/
theorem job_good (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hf : 8 ≤ f) (hfS : f ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (hT : TablesAt m0 S productsRodata) (hI : ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf workerIdTlsIndexLabel))
    (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hbo : ∀ b ∈ bo, b ∈ own) (hO : ∀ x, Out x → ∃ b ∈ bo, InRange b.1 b.2 x) (hq : (qs, 384 * T) ∈ own) (hh : ∀ b ∈ B, b ∈ own) (hn : (qs, 384 * T) ∉ B) (hnb : ∀ b ∈ bo, b ∉ B) (hnq : (qs, 384 * T) ∉ bo) (V : ViewAt m0 qs T m) {P : DataMem → Prop} (hP : Reads (TaskIn m0 B (foldF 2128)) P m.dmem) :
    (foldView m0 qs T).Good P (TaskIn m0 B (foldF 2128)) Out s.dmem := by
  have mine : ∀ {x}, ((foldView m0 qs T).Slots x ∨ (∃ w ∈ (foldView m0 qs T).words, InRange w.1 8 x) ∨ TaskIn m0 B (foldF 2128) x ∨ Out x) → Mine S rw own m0 x := fun hx ↦ (job_mine (Sd := Sd) H h hS hbo hO hq hh hx).1
  have keep : ∀ x, x ≠ tb + addrOf inTaskDtpoffLabel → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ hs.same x hx
  have km : ∀ x, Mine S rw own m0 x → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ keep x (h.mine H (by have := H.room; omega) hx).2.2.2.2
  have kr : ∀ x, InRegions jobRo x → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ keep x (R.free x hx).2.2.2
  obtain ⟨b1, b2, -, -, b5, b6⟩ := own_live h hq
  have stk : ∀ {o n : Nat} {x}, o + n ≤ 3072 → InRange (gf m0 o) n x → ¬ (foldView m0 qs T).Slots x := fun ho hx hx' ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hx ho
    exact h.own_stk H hq hx' (gf_slot H hi)
  have wd : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 m o v → (∀ i < 8, Mine S rw own m0 (gf m0 o + BitVec.ofNat 64 i)) → WordAt s.dmem (gf m0 o) 8 v ∧ (gf m0 o).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ (foldView m0 qs T).Slots (gf m0 o + BitVec.ofNat 64 i) := fun ho hw hm ↦
    ⟨hw.of_agree fun i hi ↦ km _ (hm i hi), gf_wrap H ho, fun i hi ↦ stk ho (inRange_lt' hi)⟩
  have wd2 : ∀ {o z v : Nat}, o + z + 8 ≤ 3072 → FW m0 m (o + z) v → (∀ i < 8, Mine S rw own m0 (off (gf m0 o) z + BitVec.ofNat 64 i)) →
      WordAt s.dmem (off (gf m0 o) z) 8 v ∧ (off (gf m0 o) z).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ (foldView m0 qs T).Slots (off (gf m0 o) z + BitVec.ofNat 64 i) := fun {o z v} ho hw hm ↦ by
    have e : off (gf m0 o) z = gf m0 (o + z) := (gf_add m0 o z).symm
    rw [e] at hm ⊢
    exact wd ho hw hm
  have tl : ∀ i < 16, InRegions jobRo (addrOf tlsIndex + BitVec.ofNat 64 i) := fun i hi ↦ ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), inRange_lt' hi⟩
  have T1 := (R.sub (ts' := tableRegions productsRodata) fun _ h ↦ List.mem_append_left _ h).tablesAt (Sr := 0) H h hf (by omega) hT
  have I1 := R.tlsIndexAt H h (t := addrOf workerIdTlsIndexLabel) (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hI
  have slots : ∀ {x}, InRegions jobRo x → ¬ (foldView m0 qs T).Slots x := fun hx hs ↦ Two.ro_slots H h R (mine (.inl hs)) hx
  refine ⟨⟨fun w hw ↦ ?_, fun i hi ↦ ?_, b6, (by decide : 8 + 24 * 12 ≤ 384), ⟨fun i hi ↦ ?_, I1.2.1, I1.2.2.of_agree fun i hi ↦ ?_⟩, fun i hi ↦ slots (tl i hi), gf_wrap H (by decide), gf_wrap H (by decide)⟩, fun t ht ↦ ?_, fun d hd ↦ hP d fun x hx ↦ (hd x hx).trans (km x (mine (.inr (.inr (.inl hx))))),
    fun x hx ↦ ⟨?_, ?_⟩, fun x hx hx' ↦ ?_⟩
  · have mw := fun i (hi : i < 8) ↦ mine (x := w.1 + BitVec.ofNat 64 i) (.inr (.inl ⟨w, hw, inRange_lt' hi⟩))
    simp only [SlotView.words, foldView, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wd (o := 1680) (by decide) V.data.1 mw
    · exact wd2 (o := 1680) (z := 8) (by decide) ((by decide : 1688 = 1680 + 8) ▸ V.data.2) mw
    · exact wd (o := 672) (by decide) V.slots.1 mw
    · exact wd2 (o := 672) (z := 8) (by decide) ((by decide : 680 = 672 + 8) ▸ V.slots.2.1) mw
    · exact wd2 (o := 672) (z := 16) (by decide) ((by decide : 688 = 672 + 16) ▸ V.slots.2.2) mw
    · exact wd (o := 2448) (by decide) V.rc mw
  · rw [km _ (mine (.inl (inRange_lt' hi)))]
    exact b1 i hi
  · rw [kr _ (tl i hi)]; exact I1.1 i hi
  · have := kr _ (tl (8 + i) (by omega))
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · obtain ⟨⟨t1, t2⟩, -, t3, -⟩ := T1 t ht
    refine ⟨fun i hi ↦ ?_, t3, t2⟩
    rw [kr _ ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), inRange_lt' hi⟩]
    exact t1 i hi
  · rcases hx with ⟨w, hw, hx⟩ | hx | hx | hx
    · have e : ∀ o i, off (gf m0 o) i = gf m0 (o + i) := fun o i ↦ (gf_add m0 o i).symm
      simp only [SlotView.words, foldView, List.mem_cons, List.not_mem_nil, or_false, e] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact stk (by decide) hx
    · exact slots ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
    · obtain ⟨r, hr, hx⟩ := hx
      exact slots ⟨r, List.mem_append_left _ hr, hx⟩
    · rcases hx with ⟨b, hb, hx⟩ | ⟨r, hr, hx⟩
      · exact fun hx' ↦ hn (own_eq h (hh b hb) hq hx hx' ▸ hb)
      · exact stk ((by decide : ∀ r ∈ foldF 2128, r.1 + r.2 ≤ 3072) r hr) hx
  · -- Nothing that is read is an output.
    have fr : ∀ {o n : Nat}, o + n ≤ 3072 → InRange (gf m0 o) n x → ¬ Out x := fun ho hy hy' ↦ by
      obtain ⟨b, hb, hy'⟩ := hO x hy'
      obtain ⟨i, hi, rfl, -, -⟩ := gf_in hy ho
      exact h.own_stk H (hbo b hb) hy' (gf_slot H hi)
    rcases hx with ⟨w, hw, hx⟩ | hx | hx | hx
    · have e : ∀ o i, off (gf m0 o) i = gf m0 (o + i) := fun o i ↦ (gf_add m0 o i).symm
      simp only [SlotView.words, foldView, List.mem_cons, List.not_mem_nil, or_false, e] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact fr (by decide) hx
    · exact fun hy ↦ Two.ro_slots H h R (mine (.inr (.inr (.inr hy)))) ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
    · obtain ⟨r, hr, hx⟩ := hx
      exact fun hy ↦ Two.ro_slots H h R (mine (.inr (.inr (.inr hy)))) ⟨r, List.mem_append_left _ hr, hx⟩
    · rcases hx with ⟨b, hb, hx⟩ | ⟨r, hr, hx⟩
      · exact fun hy ↦ let ⟨b', hb', hy'⟩ := hO x hy; hnb b' hb' (own_eq h (hh b hb) (hbo b' hb') hx hy' ▸ hb)
      · exact fr ((by decide : ∀ r ∈ foldF 2128, r.1 + r.2 ≤ 3072) r hr) hx
  · obtain ⟨b, hb, hx⟩ := hO x hx
    exact hnq (own_eq h hq (hbo b hb) hx' hx ▸ hb)

/-- **Each byte of the job may be used by the claims** of the dispatch, whose site is `verticalSite`. -/
theorem job_byte (h' : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own m) (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (O : OffPool σ T pool wp cell sc m0 jobRo) (G : ∀ r ∈ jobRo, GotApart r.1 r.2)
    (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hbo : ∀ b ∈ bo, b ∈ own) (hO : ∀ x, Out x → ∃ b ∈ bo, InRange b.1 b.2 x) (hq : (qs, 384 * T) ∈ own) (hh : ∀ b ∈ B, b ∈ own) : ∀ x, (foldView m0 qs T).Bytes (TaskIn m0 B (foldF 2128)) Out x →
      JobByte verticalSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun x hx ↦ by
  have ro : InRegions jobRo x → JobByte verticalSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun hx ↦
    RoAt.job_byte H h' R O G hS (by decide) hs hx
  have own' : ((foldView m0 qs T).Slots x ∨ (∃ w ∈ (foldView m0 qs T).words, InRange w.1 8 x) ∨ TaskIn m0 B (foldF 2128) x ∨ Out x) → JobByte verticalSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun hx ↦ by
    obtain ⟨a1, a2, a3⟩ := job_mine (Sd := Sd) H h hS hbo hO hq hh hx
    exact h'.mine_byte H hS hs a1 a2 a3
  rcases hx with hx | (hx | hx | hx | hx) | hx
  · exact own' (.inl hx)
  · exact own' (.inr (.inl hx))
  · exact ro ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
  · obtain ⟨r, hr, hx⟩ := hx
    exact ro ⟨r, List.mem_append_left _ hr, hx⟩
  · exact own' (.inr (.inr (.inl hx)))
  · exact own' (.inr (.inr (.inr hx)))

end

end

#guard_axioms job_good
#guard_axioms job_byte

end ProverAsm.Bus.X64.Products.Vert
