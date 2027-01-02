module

public import ProverAsm.Witness.X64.FromCommitted.Pooled.Code
public import ProverAsm.Witness.X64.FromCommitted.Spec
public import ProverAsm.Runtime.X64.DispSite.Rt
import ProverAsm.Heavy

/-!
# `from_committed`'s pool dispatch

- `AtTasks.pt`: a state before the tasks is one before a dispatch (`Pt`).
- `fc_end`: the memory after the tasks.
- `AtTasks.jobAt`: the tasks are a job of the site (`JobAt`).
- `AtTasks.ran`: the site's end gives `Ran`.
- `dispatchSite`: the dispatch between directives `213` and `331` (`DispatchSite`), from `drain`'s contract and the trampoline's claims.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Pooled

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Witness.X64.Tramp.Fc (FcEnv)

@[expose] public section

/-- The bytes of the extent, which the tasks write. -/
def Ext (c : Fn) (ext q : BitVec 64) : Prop := InRange ext (2560000 * c.w) q

/-- The job. -/
def job [Host] (c : Fn) (ext sv : BitVec 64) : Job :=
  forEachJob fromCommittedTrampoline (c.env ext sv).data (addrOf fromCommittedVtableLabel) c.w

end

public section

section
variable [Host] {c : Fn} {σ1 : RtState} {ext sv : BitVec 64} {s : MachineData} {q : BitVec 64} {Sd : Nat}

/-- The vtable's region is one of the precondition's. -/
theorem vt_mem : (addrOf fromCommittedVtableLabel, vtableCall + 8) ∈ c.rs := by
  simp [Fn.rs, vtableRegions, dispatchVtables, fromCommittedVtables]

omit [Host] in
theorem vt_in {vt : BitVec 64} (h : InRange (vt + BitVec.ofNat 64 vtableCall) 8 q) : InRange vt (vtableCall + 8) q :=
  BarFix.sub h (Nat.le_refl _) (by decide)

/-- The vtable's entry is the trampoline's. -/
theorem vt_at (hc : c.Pre) : VtableSlotAt c.m.dmem (addrOf fromCommittedVtableLabel) vtableCall (Kraken.label! fromCommittedTrampoline) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := hc
  exact hv (fromCommittedVtableLabel, fromCommittedTrampoline) (List.mem_singleton_self _)

theorem vt_mapped (hc : c.Pre) (h : InRange (addrOf fromCommittedVtableLabel + BitVec.ofNat 64 vtableCall) 8 q) : (c.m.dmem.get? q).isSome :=
  LocalJob.mapped_at (vt_at hc).1.1 h

/-- `IN_TASK`'s byte is none of the precondition's read-only regions: none of them has one byte. -/
theorem it_not_ro : (c.it, 1) ∉ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel] := by
  have ht : ∀ t ∈ fromCommittedTables, t.2.length ≠ 1 := by decide +kernel
  simp only [tableRegions, vtableRegions, dispatchVtables, tlsIndexRegions, List.map_map, List.mem_append, List.mem_map,
    Function.comp_def, Prod.mk.injEq, List.mem_singleton, exists_eq_left, not_or, not_exists, not_and]
  exact ⟨⟨fun t hm _ h1 ↦ ht t hm h1, fun _ _ _ h1 ↦ absurd h1 (by decide)⟩, fun _ h1 ↦ absurd h1 (by decide)⟩

/-- The words of the threads' code: read only, and not `IN_TASK`'s byte, which the call writes. -/
theorem threadRo (hc : c.Pre) (hT : 2 ≤ c.T) (h : ThreadRo q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ (c.m.dmem.get? q).isSome ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRange c.it 1 q ∧
      ¬ PoolMem c.pool c.wp c.T c.m.dmem q ∧ ¬ LateMem c.σ c.T c.sc.tbs q := by
  have hP := hc.poolReady
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := hc
  obtain ⟨h1, h2, -, h4, h5⟩ := hSA.2.2.2.2.1 hT q h
  exact ⟨h1, h2, (hSA.2.2.2.2.2 hT).1 q (.inr h), h4, fun hx ↦ it_not_ro (h5 _ Fn.Pre.it_mem hx),
    (hP.2.2.2.1 hT).2.2 q h⟩

/-- **What a dispatch reads and nobody writes** is before the tasks as at the entry. -/
theorem ro_same (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hT : 2 ≤ c.T) (hq : ReadOnly c.cell fromCommittedVtableLabel q) :
    s.dmem.get? q = c.m.dmem.get? q := by
  have scr : ∀ {q}, scratch c.m c.S q → scratchRet c.m c.S q := fun hx ↦ by unfold scratch scratchRet InRange at *; omega
  rcases hq with hq | hq | hq | hq
  · exact h.pool q (.inr (.inl (.inl hq)))
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := threadRo hc hT hq
    refine h.past.same q ?_
    rintro ((hx | hx | hx | (hx | hx) | ⟨i, hi, hx | hx⟩ | hx | hx) | hx)
    · exact h1 (scr hx)
    · exact h2 hx
    · exact some_none h3 hx
    · exact h6 hx
    · exact h7 hx.2
    · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩
    · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
    · exact h2 hx
    · exact some_none h3 hx
    · exact h5 hx
  · have hin := vt_in hq
    refine h.past.same q ?_
    rintro ((hx | hx) | hx)
    · exact (hc.reg vt_mem hin).1 (scr hx)
    · exact hc.rs_disp vt_mem hin (vt_mapped hc hq) hx
    · exact not_both_of_apart (hc.itApart vt_mem (show 1 < vtableCall + 8 by decide)) (hc.noWrap Fn.Pre.it_mem) (hc.noWrap vt_mem) hx hin
  · exact h.pool q (.inr (.inl (.inr (.inl hq))))

/-- **The entry, as the pool's lemmas take it.** -/
theorem entryOk (hc : c.Pre) :
    EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf fromCommittedVtableLabel) c.m := by
  have hP := hc.poolReady
  have hrt := hc.2.2.1
  have hvt := fun q hq ↦ vt_mapped (q := q) hc hq
  have hreg := fun q hq ↦ hc.reg vt_mem (vt_in (q := q) hq)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, hSO, -⟩ := hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hSA
  have nil : ∀ {q}, InRegions (c.sc.regions c.T ++ []) q → InRegions (c.sc.regions c.T) q := fun ⟨r, hr, hx⟩ ↦
    ⟨r, by rwa [List.append_nil] at hr, hx⟩
  refine ⟨hrt, hP, ⟨a1, a2, a3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, a6⟩, hSO, fun q ⟨_, hr, _⟩ ↦ (nomatch hr), fun _ _ _ ⟨_, hr, _⟩ ↦ (nomatch hr),
    fun q hq ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := a4 q hq
    exact ⟨h1, h2, h3, fun hx ↦ by
      obtain ⟨r, hr, hx⟩ := nil hx
      exact h4 ⟨r, List.mem_append_left _ hr, hx⟩⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := a5 hT q hq
    exact ⟨h1, h2, h3, h4, fun _ hr ↦ (nomatch hr)⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := hreg q hq
    exact ⟨hvt q hq, h2, h1, fun hx ↦ h4 (nil hx)⟩

/-- **A state before the tasks is one before a dispatch.** -/
theorem pt (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hT : 2 ≤ c.T) (hS : Sd + 360 ≤ c.S) :
    Pt site c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.m (c.fr + 8#64) Sd c.sc.lines σ1 s := by
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat (by omega)
  have e8 : (c.fr + 8#64).toNat = c.fr.toNat + 8 := f3 (o := 8) (by decide)
  have hal : (rspOf c.m).toNat % 16 = 8 := hc.2.1
  have hlow := hc.2.2.1.1.1
  have hP := hc.poolReady
  have hP' := h.past.rt.2.2.1
  have W := (hP'.1.2.1 hT).words
  have hanw := (hP.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  have hd : drainFrame = 128 := rfl
  have hN : site.N = 224 := rfl
  have arr : ∀ q, InRange (c.pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange c.wp (workerBytes * c.T) q → s.dmem.get? q = c.m.dmem.get? q :=
    fun q hq ↦ h.pool q (.inl ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (by decide) (by decide))) fun hq ↦ .inr (.inl hq)⟩)
  have hgp : NoWrap (addrOf globalPanicCountLabel) 8 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPF, -⟩ := hc
    exact hPF.1.1
  refine ⟨hT, ⟨_, entryOk hc⟩, by omega, by omega, by omega, fun q h1 h2 ↦ ?_, .of_agree (fun q hn hm ↦ ?_) (fun q ho ↦ .inl (h.past.own ho))
    (fun i hi q hx ↦ .inl (.inr (.inr ⟨i, hi, hx⟩))) h.past.rt.2.2.2.2.2.2.2 hanw arr
    (fun q ⟨i, h0, hi, hx⟩ ↦ h.pool q (.inr (.inr (.inr ⟨i, h0, hi, by rwa [← (hP.1.2.2.2.1 i hi).2.2.2.2.1]⟩)))),
    fun b hb hn _ ↦ ?_, h.past.rt.1, hP'.1.2.2.2.1,
    ⟨W.1, W.2.1, W.2.2.1, W.2.2.2.2.2, W.2.2.2.1, W.2.2.2.2.1⟩, fun q hq ↦ ro_same h hc hT hq, fun q hq ↦ (hc.reg vt_mem (vt_in hq)).2.2.2.2,
    hgp, fun x hx ↦ ?_⟩
  · exact (Fn.stk_iff hc.2.2.1.1 (by omega)).2.2.1.2 (by omega)
  · exact h.past.kept q (fun hx ↦ hn (.inl hx)) hm
  · refine h.past.rt.2.1 b hb (fun hx ↦ ?_) (fun hx ↦ (nomatch hx))
    obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
    exact hn i (List.mem_range.mp hi) e.symm
  · rw [List.mem_singleton.1 (show x ∈ [((.r12 : Reg64), 9223372036854775808)] from hx)]
    exact h.r12

end

section
variable [Host] {c : Fn} {σ1 : RtState} {ext sv : BitVec 64} {s : MachineData} {q : BitVec 64} {S1 S2 Sd : Nat}

omit [Host] in
theorem ext_size : (c.env ext sv).extSize = 2560000 * c.w := by
  show 8 * (25 * (12800 * c.w)) = _
  omega

/-- The blocks that the tasks write are the extent's. -/
theorem w_ext (he : (c.env ext sv).Ok S1 S2) {cl : Claim} (h : blocksW (bufsRanges (c.env ext sv).bufs) cl q) : Ext c ext q := by
  obtain ⟨g, _, hg⟩ := h
  obtain ⟨b, hb, hx⟩ := inRanges_bufs.mp hg
  have hnw := he.bufsOk.noWrap b hb
  simp only [FcEnv.bufs, List.mem_singleton] at hb
  subst hb
  have hx : InRange ext (c.env ext sv).extSize q := Buf.inRange_of hnw hx
  rwa [ext_size] at hx

theorem ext_j (hq : Ext c ext q) : (c.env ext sv).J q :=
  .inl ⟨_, List.mem_singleton_self _, by
    show InRange ext (c.env ext sv).extSize _
    rw [ext_size]; exact hq⟩

/-- No byte of the job is `WORKER_ID`'s. -/
theorem cell_no (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (h224 : 224 ≤ c.S) (hw : 0 < c.w) (hq : (c.env ext sv).J q) : ¬ InRange c.cell 8 q :=
  fun hx ↦ (h.job_byte hc h224 hw hq).2.1 (.inl (.inr (.inr (.inr (.inl hx)))))

/-- **The tasks' blocks**, in memory `d` that holds the job's invariant. -/
theorem blocks_ok (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (h224 : 224 ≤ c.S) (hw : 0 < c.w) (he : (c.env ext sv).Ok S1 S2) {d : DataMem}
    (hinv : (c.env ext sv).Inv d) :
    BlocksOk (bufsRanges (c.env ext sv).bufs) (decodeCommitted (c.env ext sv).cm (25 * (c.env ext sv).n)) (c.env ext sv).Rd c.cell :=
  he.blocksOk hinv fun _ hi ↦
    ⟨fun hx ↦ cell_no h hc h224 hw (.inl ⟨_, List.mem_singleton_self _, hx⟩) (Tramp.Run.inRange_add hi),
      fun hx ↦ cell_no h hc h224 hw (.inr hx) (Tramp.Run.inRange_add hi)⟩

/-- **The memory after the tasks**, off what a dispatch changes besides: the model's values in the extent, the other bytes as before. -/
theorem fc_end (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (h224 : 224 ≤ c.S) (hw : 0 < c.w) (he : (c.env ext sv).Ok S1 S2) {σ' : RtState}
    {l l' : Nat → BitVec 64 × Nat} {m m' : MachineData} {Free : BitVec 64 → Prop} (hinv : (c.env ext sv).Inv m.dmem)
    (D : DrainEnd Sd c.T (job c ext sv) 0 (c.env ext sv).eff Free c.rt σ1 c.sc.tbs c.sc.off l m m' σ' l')
    (hq : ¬ Hole Sd c.T σ1 l Free m q) :
    (Ext c ext q → m'.dmem.get? q = some (c.extByte ext m.dmem q)) ∧ (¬ Ext c ext q → m'.dmem.get? q = m.dmem.get? q) := by
  have hB := blocks_ok h hc h224 hw he hinv
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, -⟩ := (D.post (Keep := True)).inOrder (upToBlocks_eq _) (blocks_commute hB).upTo
  have hcov := bufs_cover (p := q) he.bufsOk (n := (job c ext sv).tasks) fun b hb ↦ by
    simp only [FcEnv.bufs, List.mem_singleton] at hb; subst hb; exact le_rfl
  have hiff : (∃ b ∈ (c.env ext sv).bufs, InRange b.base b.size q) ↔ Ext c ext q := by
    simp only [FcEnv.bufs, List.mem_singleton, exists_eq_left]
    show InRange ext (c.env ext sv).extSize q ↔ _
    rw [ext_size]; rfl
  rw [hso q hq, runClaims_blocks hB ht, get?_blocksLoop hB.ok]
  exact ⟨fun hx ↦ ite_eq_left (hcov.mpr (hiff.mpr hx)), fun hx ↦ ite_eq_right fun h' ↦ hx (hiff.mp (hcov.mp h'))⟩

/-- **The tasks are a job of the site.** -/
theorem jobAt {Stp : MachineState → Prop} (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hw : 0 < c.w) (hT : 2 ≤ c.T) (hS : Sd + 360 ≤ c.S) (h1 : S2 + 1500 ≤ Sd)
    (h2 : Keccak.linearStack ≤ S2) (h3 : 680 ≤ S2) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hcl : FcClaims Stp c.rt Sd S2) :
    JobAt site c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.m (c.fr + 8#64) Sd c.sc.lines σ1 (job c ext sv) (c.env ext sv).J
      (fun _ ↦ (c.env ext sv).Rd) (blocksW (bufsRanges (c.env ext sv).bufs)) (c.env ext sv).eff (Ext c ext) Stp s := by
  have h224 : 224 ≤ c.S := by omega
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat h224
  have e8 : (c.fr + 8#64).toNat = c.fr.toNat + 8 := f3 (o := 8) (by decide)
  have hlow := hc.2.2.1.1.1
  have hdr : drainFrame = 128 := rfl
  have he := h.env_ok hc h224 hw h1 h2 h3
  have jb := fun {q} (hq : (c.env ext sv).J q) ↦ h.job_byte hc h224 hw hq
  have hinv0 : (c.env ext sv).Inv s.dmem := h.env_inv hc h224 hw (fun _ h ↦ h) fun _ _ ↦ rfl
  have invm : ∀ {m : MachineData}, (∀ q, (c.env ext sv).J q → m.dmem.get? q = s.dmem.get? q) → (c.env ext sv).Inv m.dmem := fun hm ↦
    FcEnv.inv_of_agree hinv0 (fun q hq ↦ hm q (.inr hq)) fun q hq ↦ by rw [hm q hq]; exact (jb hq).2.2.2
  have hwl : c.w < 2 ^ 62 := by
    have := (h.past.rt.1.2.1.2.2 _ (h.live ▸ List.mem_append_left _ (Fn.sv_mem (ext := ext) hw))).2.1
    unfold NoWrap at this
    simp only at this
    omega
  refine
    { data := by show c.fr + 128#64 = c.fr + 8#64 + 120#64; rw [BitVec.add_assoc]; rfl
      vtable := rfl
      entry := vt_at hc
      tasks := ?_
      small := hwl
      byte := fun q hq ↦ ?_
      reads := fun _ q _ hq ↦ .inl (.inr hq)
      writes := fun cl q _ hq ↦ ⟨ext_j (w_ext he hq), w_ext he hq⟩
      wr := fun q hq ↦ ?_
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_
      loc := fun {m m' σ' l'} D hm q h1 h2 ↦ (fc_end h hc h224 hw he (invm hm) D h1).2 h2 }
  · show c.w = (s.regs.get64 .r15).toNat
    rw [h.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hwl (by decide))]
  · obtain ⟨j1, j2, j3, j4⟩ := jb hq
    have on : ∀ {a : Nat}, c.fr.toNat + 8 - (Sd + 136) ≤ q.toNat → q.toNat < c.fr.toNat + a → a ≤ 80 → False := fun {a} h1 h2 h3 ↦
      j1.elim (fun h ↦ h ((Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 (by omega))) fun h ↦ by omega
    refine ⟨j4, j2, j3, fun hx ↦ on (a := 8) (by omega) (by omega) (by decide), fun ⟨x, hx, hin⟩ ↦ ?_⟩
    have hx : x ∈ [(28, 4), (16, 8)] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [in_iff (by omega) (by decide)] at hin
      exact on (a := 40) (by omega) (by omega) (by decide)
    · rw [in_iff (by omega) (by decide)] at hin
      exact on (a := 32) (by omega) (by omega) (by decide)
  · have hr := (h.block hc (Fn.ext_mem (sv := sv) hw) hq).2.2
    refine ⟨fun hs ↦ hc.stk_disp hs (rtMem_disp hr), hc.rt_pool hr, fun hy ↦ ?_⟩
    rcases hy with hy | hy | hy | hy
    · exact hc.rt_pool hr (static_byte (.inl hy))
    · obtain ⟨-, r2, r3, r4, -⟩ := threadRo hc hT hy
      rcases hr with hr | hr | ⟨i, hi, hr⟩
      · exact r2 hr
      · exact some_none r3 hr
      · exact r4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hr⟩
    · exact hc.rs_disp vt_mem (vt_in hy) (vt_mapped hc hy) (rtMem_disp hr)
    · exact hc.rt_pool hr (static_byte (.inr hy))
  · have hinv := invm hm
    have hB := blocks_ok h hc h224 hw he hinv
    obtain ⟨-, own, hC, hcl⟩ := hcl
    refine (ClaimRunAlloc.dispatch (ids := False) hd hA (hC.ok hA.stops) (fun short ↦ by
      have h' := hcl short (c.env ext sv) c.T c.sc.tbs (addrOf fromCommittedVtableLabel) c.cell (he.because short) fun p hp ↦ (jb hp).2.2.1.2.1
      unfold FcEnv.Claims at h'
      exact ClaimRunAlloc.mono_stop (H := Host.because short) (fun _ ↦ .inl) h') (blocks_confined hB) (fun cl cl' _ _ ha q ⟨g, hg, hq⟩ ↦ ⟨fun ⟨g', hg', hq'⟩ ↦ ?_, hB.apart g q hq⟩) hJ
      (fun cl d _ hag hmj ↦ FcEnv.inv_of_agree hinv (fun q hq ↦ hag q (.inl hq)) hmj) (fun q hq ↦ ?_) (fun h ↦ h.elim)).mono fun _ h ↦ h.imp_left hC.drain
    · simp only [List.mem_range'_1] at hg hg'
      exact hB.disjoint g g' q (by rcases ha with h | h <;> omega) hq hq'
    · have := h.holeUnmapped hc q hq
      rwa [← Option.not_isSome, hmap, Option.not_isSome]

/-- **The site's end is the end of the tasks.** -/
theorem ran {k : Nat} (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hw : 0 < c.w) (hT : 2 ≤ c.T) (hS : Sd + 360 ≤ c.S)
    (he : (c.env ext sv).Ok S1 S2) {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {st : MachineState}
    (E : SiteEnd site k c.rt c.T c.pool c.wp c.cell c.sc (c.fr + 8#64) Sd c.sc.lines σ1 (job c ext sv) (c.env ext sv).J (c.env ext sv).eff
      (Ext c ext) s σ2 l2 st) : Ran c σ1 σ2 l2 (Sd + 136) ext s st.data := by
  have h224 : 224 ≤ c.S := by omega
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat h224
  have e8 : (c.fr + 8#64).toNat = c.fr.toNat + 8 := f3 (o := 8) (by decide)
  have hlow := hc.2.2.1.1.1
  have hdr : drainFrame = 128 := rfl
  have hP := h.past.rt.2.2.1
  have hanw := (hP.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  have jb := fun {q} (hq : (c.env ext sv).J q) ↦ h.job_byte hc h224 hw hq
  refine ⟨E.dispatchRt hT hP (fun i hi q hq hx ↦ hc.rt_pool (.inr (.inr ⟨i, hi, hq⟩)) (h.past.pool (.inl hx))) (fun i h0 hi j hj e ↦ ?_), E.new, E.kept,
    E.hole, fun q hq ↦ E.off q (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ hq (.inr (.inl ⟨hw, hx⟩))) fun ⟨x, hx, hin⟩ ↦ ?_,
    fun q _ hq ↦ ?_, E.rsp.trans h.rsp.symm, E.regs (.r15, .kept) (List.mem_singleton_self _), E.df⟩
  · -- no thread's record is a line
    have hl := ((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1
    have hpos := (h.past.rt.1.2.1.2.2 _ hl).2.2.2.2.1
    have hin : InRange (σ1.thr i) threadBytes (σ1.thr i + BitVec.ofNat 64 0) := Tramp.Run.inRange_add hpos
    have et := congrFun h.past.rt.2.2.2.2.2.2.2.2 i
    exact hc.rt_pool (.inr (.inr ⟨j, hj, by rw [← e]; exact hin⟩)) (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl (by rw [← et]; exact hin)⟩⟩))
  · exact hq (.inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩))))))
  · refine hq (.inl (.inr (.inr (.inr (.inl ?_)))))
    rcases hx with hx | ⟨i, -, hi, hx⟩
    · exact .inr ⟨hT, hx⟩
    · refine .inl ⟨hT, .inr (.inl ?_)⟩
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hx ⊢
      unfold workerBytes at h1
      bv_omega
  · refine hq (.inl (.inl ?_))
    have e2 : (c.fr + 8#64 - BitVec.ofNat 64 (Sd + 136)).toNat = c.fr.toNat + 8 - (Sd + 136) := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e8]; omega
    unfold scratch
    rw [h.rsp, Sym.inRange_iff (by rw [e2]; omega), e2]
    omega
  · rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact hq (.inl (.inr (.inl hx)))
    · exact hq (.inl (.inr (.inr (.inl hx))))
    · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
  · have hx : x ∈ [(28, 4), (16, 8)] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine hq (.inr (.inr ?_))
    have h24 : (c.fr + 24#64).toNat = c.fr.toNat + 24 := f3 (o := 24) (by decide)
    rw [Sym.inRange_iff (by rw [h24]; omega), h24]
    rcases hx with rfl | rfl <;> (rw [in_iff (by omega) (by decide)] at hin; omega)
  · -- the extent's values
    obtain ⟨m, m', D, d1, d2, d3⟩ := E.ends
    have hj : (c.env ext sv).J q := ext_j hq
    have hinv0 : (c.env ext sv).Inv s.dmem := h.env_inv hc h224 hw (fun _ h ↦ h) fun _ _ ↦ rfl
    have hinv : (c.env ext sv).Inv m.dmem :=
      FcEnv.inv_of_agree hinv0 (fun q hq ↦ d1 q (.inr hq)) fun q hq ↦ by rw [d1 q hq]; exact (jb hq).2.2.2
    rw [d3 q hj, (fc_end h hc h224 hw he hinv D (d2 q hj)).1 hq]
    refine congrArg (fun f ↦ some (fromCommittedVal (2 ^ c.sh.nLog) c.w ext f q)) (decodeCommitted_congr _ hc.col_le _ _ fun p hp ↦ ?_)
    refine d1 p (.inr (.inr ⟨(NativeRustcX64.reg c.m .r8, 200 * 2 ^ c.sh.nLog), List.mem_append_left _ (List.mem_singleton_self _), ?_⟩))
    rwa [show 200 * 2 ^ c.sh.nLog = 8 * (25 * 2 ^ c.sh.nLog) by omega]

/-- **`from_committed`'s pool dispatch**, from `drain`'s contract and the trampoline's claims, for any set of stops `Stp` that a dispatch may have. -/
theorem dispatchSite {Stp : MachineState → Prop} (hStp : StopsOk Stp) {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code k) {rt : Runtime}
    {cell : BitVec 64} {off : Nat} (hd : DrainSpecMachine rt Sd cell off) (hcl : FcClaims Stp rt Sd S2) (h1 : S2 + 1500 ≤ Sd)
    (h2 : Keccak.linearStack ≤ S2) (h3 : 680 ≤ S2) (hbud : rt.budget ≤ Sd + drainFrame) : DispatchSite Stp k rt cell off (Sd + 136) := by
  rintro c σ1 ext sv st rfl rfl rfl hc hS hw hT hpc h
  have hw : 0 < c.w := by omega
  have hS : Sd + 360 ≤ c.S := by omega
  refine (site_run site_ok hp (pt h hc hT hS) hpc h.rsp h.df hbud hStp (jobAt h hc hw hT hS h1 h2 h3 hd hcl)).mono fun st' hr ↦
    hr.imp_right fun ⟨σ2, l2, E⟩ ↦ ⟨E.pc, σ2, l2, ran h hc hw hT hS (h.env_ok hc (by omega) hw h1 h2 h3) E⟩

#guard_axioms dispatchSite

end

end

end ProverAsm.Witness.X64.FromCommitted.Pooled
