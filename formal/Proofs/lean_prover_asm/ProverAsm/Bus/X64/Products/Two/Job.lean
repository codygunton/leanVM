module

public import ProverAsm.Bus.X64.Products.Two.MsgEnv
public import ProverAsm.Bus.X64.Products.Two.MsgSites
public import ProverAsm.Bus.X64.Products.Slots.Confined
public import ProverAsm.Bus.X64.Products.Kit.Site
public import ProverAsm.Bus.X64.Products.Kit.TaskWalk
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.SiteEntry
import ProverAsm.Heavy

/-!
# The job of `vertical::message` on the slots in the heap

`msgView`: the environment of the job, as the code writes it into the frame. `jobRo_at`: what the claims read of the file. `job_good`: the job's memory (`SlotView.Good`) at the state with `IN_TASK` set. `job_mine`, `job_byte`: its bytes
are the function's own, or read-only data, and none that the dispatch's code writes.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Runtime.X64.DispSite
open LeanVM.Semantics LeanVM.Parameters LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The environment of the job: its view at 1472, its closures at 2128, their environment at 1728, and `T` slots of 128 bytes at `q`. -/
def msgView (m0 : MachineData) (q : BitVec 64) (T : Nat) : SlotView := ⟨gf m0 992, gf m0 1472, gf m0 2128, gf m0 1728, q, T, 128, 4⟩

/-- What the claims read of the file: the constants and the `tls_index` of `WORKER_ID`. -/
def jobRo [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions productsRodata ++ tlsIndexRegions [addrOf workerIdTlsIndexLabel]

/-- The words of the frame that the trampoline reads. -/
structure ViewAt (m0 : MachineData) (q : BitVec 64) (T : Nat) (m : MachineData) : Prop where
  data : FW m0 m 992 (gf m0 1472).toNat ∧ FW m0 m 1000 (gf m0 2128).toNat
  slots : FW m0 m 1472 q.toNat ∧ FW m0 m 1480 1 ∧ FW m0 m 1488 T
  rc : FW m0 m 2128 (gf m0 1728).toNat

/-- The pieces of the frame that the job reads. -/
def jobFr : List (Nat × Nat) := [(992, 16), (1472, 24), (2128, 8)] ++ vIn 1728

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData}

/-- **The file's bytes that the claims read**, at the entry. -/
theorem jobRo_at (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 jobRo ∧ OffPool σ T pool wp cell sc m0 jobRo ∧ ∀ r ∈ jobRo, GotApart r.1 r.2 := by
  obtain ⟨-, hsafe, hreg, hro, happ⟩ := hC.workerId
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by simp [InRange]
  have R1 := (ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩).sub (ts' := tableRegions productsRodata) fun _ h ↦ List.mem_append_right _ h
  have R2 : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tlsIndexRegions [addrOf workerIdTlsIndexLabel]) := by
    refine ⟨fun r hr ↦ (hsafe r hr).1, fun r hr ↦ (hro r hr).1, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
    have h1 := (hsafe r hr).2 _ hq
    rw [eq_add_off] at h1
    have hw : ∀ r' ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)], ¬ InRange r'.1 r'.2 q := fun r' hr' hx ↦ not_both_of_apart (happ r hr r' hr') (hro r hr).1.1 (hreg.1 r' hr').1.1 hq hx
    refine ⟨h1.1, fun ⟨r', hr', hx⟩ ↦ ?_, ⟨h1.2, fun hT hx ↦ ?_⟩, fun e ↦ hw _ (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [e]; exact hself)⟩
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact hC.constants.1 q ⟨r', hr', hx⟩ ⟨r, List.mem_append_right _ hr, hq⟩
      · exact hw r' (List.mem_append_left _ (written_mem.mp hr')) hx
    · refine hC.constantsOff q ⟨r, List.mem_append_right _ hr, hq⟩ (.inr ?_)
      exact hx.elim (fun hx ↦ .inr ⟨hT, hx⟩) fun ⟨i, _, hi, hx⟩ ↦ .inl ⟨i, hi, .inr hx⟩
  exact ⟨R1.append R2, hC.constantsOff, fun r hr ↦ (List.mem_append.mp hr).elim (hC.constants.2.2 r) fun hr ↦ (hro r hr).2.2⟩

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T f : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 m s : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own hold : List (BitVec 64 × Nat)} {q x : BitVec 64}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m)
include H h

/-- **The job's bytes besides the file's are the function's own**: in its frame, at none of the words that the site writes, or in a held block. -/
theorem job_mine (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hq : (q, 128 * T) ∈ own) (hh : ∀ b ∈ hold, b ∈ own) (hx : (msgView m0 q T).Slots x ∨ (∃ w ∈ (msgView m0 q T).words, InRange w.1 8 x) ∨ TaskIn m0 hold (vIn 1728) x) :
    Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW vmsgSite (gf m0 0) x := by
  have h1 := H.rsp
  have h3 := H.depth
  have h4 := H.room
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have frw : FrW vmsgSite (gf m0 0) x → ∃ r ∈ vmsgSite.frW, (gf m0 0).toNat + r.1 ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat + r.1 + r.2 := fun ⟨r, hr, hin⟩ ↦ by
    have hb := (by decide : ∀ r ∈ vmsgSite.frW, r.1 + r.2 ≤ 3072) r hr
    have e : (gf m0 0 + BitVec.ofNat 64 r.1).toNat = (gf m0 0).toNat + r.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    exact ⟨r, hr, hin⟩
  have blk : ∀ b ∈ own, InRange b.1 b.2 x → Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW vmsgSite (gf m0 0) x := fun b hb hin ↦ by
    have hs := h.own_stk H hb hin
    refine ⟨.inr (.inr ⟨b, hb, hin⟩), fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact hs (H.stkR.mpr (by omega))
    · obtain ⟨r, hr, a1, a2⟩ := frw hx
      have hb := (by decide : ∀ r ∈ vmsgSite.frW, r.1 + r.2 ≤ 3072) r hr
      exact hs (H.stkR.mpr (by omega))
  have fr : (∃ r ∈ jobFr, InRange (gf m0 r.1) r.2 x) → Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW vmsgSite (gf m0 0) x := fun ⟨r, hr, hin⟩ ↦ by
    obtain ⟨b1, b2⟩ := (by decide : ∀ r ∈ jobFr, r.1 + r.2 ≤ 3072 ∧ ∀ r' ∈ vmsgSite.frW, r'.1 + r'.2 ≤ r.1) r hr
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
  rcases hx with hx | ⟨w, hw, hx⟩ | ⟨b, hb, hx⟩ | ⟨r, hr, hx⟩
  · exact blk _ hq hx
  · simp only [SlotView.words, msgView, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr ⟨(992, 16), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(992, 16), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(1472, 24), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(1472, 24), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(1472, 24), by decide, sub (z := 16) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(2128, 8), by decide, hx⟩
  · exact blk b (hh b hb) hx
  · exact fr ⟨r, List.mem_append_right _ hr, hx⟩


omit h in
/-- The bytes of the job that the claims write are none that they read. -/
theorem ro_slots (hl : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (hm : Mine S rw own m0 x) : ¬ InRegions jobRo x := fun ht ↦ by
  have hn := R.now H hl ht
  rcases hm with ⟨hm, -⟩ | hm | ⟨b, hb, hm⟩
  · exact hn.2.2.2.2.2 (stk_ret H hm)
  · exact (R.free x ht).2.1 (inr_reg (inl_reg hm))
  · rcases hl.own_src hb hm with hx | hx
    · rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact (R.free x ht).1 hx
      · obtain ⟨r, hr, hin⟩ := ht
        exact not_none_of_some (mapped_in (R.map r hr) hin) hx
      · exact (R.free x ht).2.1 (inl_reg (line_region hi hx))
    · exact (R.free x ht).2.1 (inr_reg (inr_reg hx))

/-- **The job's memory** at a state `s` that differs from the cut `m` in `IN_TASK` alone. -/
theorem job_good (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hf : 8 ≤ f) (hfS : f ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (hT : TablesAt m0 S productsRodata) (hI : ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf workerIdTlsIndexLabel))
    (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hq : (q, 128 * T) ∈ own) (hh : ∀ b ∈ hold, b ∈ own) (hn : (q, 128 * T) ∉ hold) (V : ViewAt m0 q T m) {P : DataMem → Prop} (hP : Reads (TaskIn m0 hold (vIn 1728)) P m.dmem) :
    (msgView m0 q T).Good P (TaskIn m0 hold (vIn 1728)) (fun _ ↦ False) s.dmem := by
  have mine : ∀ {x}, ((msgView m0 q T).Slots x ∨ (∃ w ∈ (msgView m0 q T).words, InRange w.1 8 x) ∨ TaskIn m0 hold (vIn 1728) x) → Mine S rw own m0 x := fun hx ↦ (job_mine (Sd := Sd) H h hS hq hh hx).1
  have keep : ∀ x, x ≠ tb + addrOf inTaskDtpoffLabel → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ hs.same x hx
  have km : ∀ x, Mine S rw own m0 x → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ keep x (h.mine H (by have := H.room; omega) hx).2.2.2.2
  have kr : ∀ x, InRegions jobRo x → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ keep x (R.free x hx).2.2.2
  obtain ⟨b1, b2, -, -, b5, b6⟩ := own_live h hq
  have stk : ∀ {o n : Nat} {x}, o + n ≤ 3072 → InRange (gf m0 o) n x → ¬ (msgView m0 q T).Slots x := fun ho hx hx' ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hx ho
    exact h.own_stk H hq hx' (gf_slot H hi)
  have wd : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 m o v → (∀ i < 8, Mine S rw own m0 (gf m0 o + BitVec.ofNat 64 i)) → WordAt s.dmem (gf m0 o) 8 v ∧ (gf m0 o).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ (msgView m0 q T).Slots (gf m0 o + BitVec.ofNat 64 i) := fun ho hw hm ↦
    ⟨hw.of_agree fun i hi ↦ km _ (hm i hi), gf_wrap H ho, fun i hi ↦ stk ho (inRange_lt' hi)⟩
  have wd2 : ∀ {o z v : Nat}, o + z + 8 ≤ 3072 → FW m0 m (o + z) v → (∀ i < 8, Mine S rw own m0 (off (gf m0 o) z + BitVec.ofNat 64 i)) →
      WordAt s.dmem (off (gf m0 o) z) 8 v ∧ (off (gf m0 o) z).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ (msgView m0 q T).Slots (off (gf m0 o) z + BitVec.ofNat 64 i) := fun {o z v} ho hw hm ↦ by
    have e : off (gf m0 o) z = gf m0 (o + z) := (gf_add m0 o z).symm
    rw [e] at hm ⊢
    exact wd ho hw hm
  have tl : ∀ i < 16, InRegions jobRo (addrOf tlsIndex + BitVec.ofNat 64 i) := fun i hi ↦ ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), inRange_lt' hi⟩
  have T1 := (R.sub (ts' := tableRegions productsRodata) fun _ h ↦ List.mem_append_left _ h).tablesAt (Sr := 0) H h hf (by omega) hT
  have I1 := R.tlsIndexAt H h (t := addrOf workerIdTlsIndexLabel) (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hI
  have slots : ∀ {x}, InRegions jobRo x → ¬ (msgView m0 q T).Slots x := fun hx hs ↦ ro_slots H h R (mine (.inl hs)) hx
  refine ⟨⟨fun w hw ↦ ?_, fun i hi ↦ ?_, b6, (by decide : 8 + 24 * 4 ≤ 128), ⟨fun i hi ↦ ?_, I1.2.1, I1.2.2.of_agree fun i hi ↦ ?_⟩, fun i hi ↦ slots (tl i hi), gf_wrap H (by decide), gf_wrap H (by decide)⟩, fun t ht ↦ ?_, fun d hd ↦ hP d fun x hx ↦ (hd x hx).trans (km x (mine (.inr (.inr hx)))),
    fun x hx ↦ ⟨?_, id⟩, fun _ hx ↦ hx.elim⟩
  · have mw := fun i (hi : i < 8) ↦ mine (x := w.1 + BitVec.ofNat 64 i) (.inr (.inl ⟨w, hw, inRange_lt' hi⟩))
    simp only [SlotView.words, msgView, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wd (o := 992) (by decide) V.data.1 mw
    · exact wd2 (o := 992) (z := 8) (by decide) ((by decide : 1000 = 992 + 8) ▸ V.data.2) mw
    · exact wd (o := 1472) (by decide) V.slots.1 mw
    · exact wd2 (o := 1472) (z := 8) (by decide) ((by decide : 1480 = 1472 + 8) ▸ V.slots.2.1) mw
    · exact wd2 (o := 1472) (z := 16) (by decide) ((by decide : 1488 = 1472 + 16) ▸ V.slots.2.2) mw
    · exact wd (o := 2128) (by decide) V.rc mw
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
      simp only [SlotView.words, msgView, List.mem_cons, List.not_mem_nil, or_false, e] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact stk (by decide) hx
    · exact slots ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
    · obtain ⟨r, hr, hx⟩ := hx
      exact slots ⟨r, List.mem_append_left _ hr, hx⟩
    · rcases hx with ⟨b, hb, hx⟩ | ⟨r, hr, hx⟩
      · exact fun hx' ↦ hn (own_eq h (hh b hb) hq hx hx' ▸ hb)
      · exact stk ((by decide : ∀ r ∈ vIn 1728, r.1 + r.2 ≤ 3072) r hr) hx

/-- **Each byte of the job may be used by the claims** of the dispatch, whose site is `vmsgSite`. -/
theorem job_byte (h' : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own m) (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (O : OffPool σ T pool wp cell sc m0 jobRo) (G : ∀ r ∈ jobRo, GotApart r.1 r.2)
    (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hq : (q, 128 * T) ∈ own) (hh : ∀ b ∈ hold, b ∈ own) : ∀ x, (msgView m0 q T).Bytes (TaskIn m0 hold (vIn 1728)) (fun _ ↦ False) x →
      JobByte vmsgSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun x hx ↦ by
  have ro : InRegions jobRo x → JobByte vmsgSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun hx ↦
    RoAt.job_byte H h' R O G hS (by decide) hs hx
  have own' : ((msgView m0 q T).Slots x ∨ (∃ w ∈ (msgView m0 q T).words, InRange w.1 8 x) ∨ TaskIn m0 hold (vIn 1728) x) → JobByte vmsgSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun hx ↦ by
    obtain ⟨a1, a2, a3⟩ := job_mine (Sd := Sd) H h hS hq hh hx
    exact h'.mine_byte H hS hs a1 a2 a3
  rcases hx with hx | (hx | hx | hx | hx) | hx
  · exact own' (.inl hx)
  · exact own' (.inr (.inl hx))
  · exact ro ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
  · obtain ⟨r, hr, hx⟩ := hx
    exact ro ⟨r, List.mem_append_left _ hr, hx⟩
  · exact own' (.inr (.inr hx))
  · exact hx.elim

end

end

#guard_axioms jobRo_at
#guard_axioms job_good
#guard_axioms job_byte

end ProverAsm.Bus.X64.Products.Two
