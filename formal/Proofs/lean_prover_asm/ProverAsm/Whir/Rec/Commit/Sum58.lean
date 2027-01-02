module

public import ProverAsm.Whir.Rec.Commit.Sum58Mem
public import ProverAsm.Whir.X64.RecDrain.Spec
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverX64V3Clmul.Whir.RecDrain.Run
import ProverAsm.Whir.X64.RecDrain.Exit
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy
public meta import Bridge.ProverAsm.Statement.Whir.X64
public meta import ProverAsm.Whir.X64.RecDrain.Contract

/-!
# The out-of-domain value's sum: the two ways to run the job (x86-64)

- `sum_pool`: the dispatch on the pool (2960 to 3072), from the contract of a claim beside other claims.
- `sum_lone`: the call of the trampoline by the body (from its entry to 3072), from its contract for one thread.

At the end of both the slots hold values that add up to the sum over all chunks (`SlotsSum`).
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open ProverAsm.Statement.Whir.X64
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Whir.X64.RecDrain (Prm OptEAt tlsA tabA dtpA dotChunk recDrainLabel recDrainSpecTo recDrainEff)
open ProverX64V3Clmul.Whir.RecDrain (RecIn RecPlaces rdB tasksOf slotsOf claimsSum rec_run slots_total optE_keep)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The slots hold the sum**: slot `w` the value `vs w`, and these add up to the sum over all chunks of 2048 rows. -/
def SlotsSum (T : Nat) (buf : BitVec 64) (p eq : List E) (d : DataMem) : Prop :=
  ∃ vs : Nat → Option E, (∀ w < T, OptEAt d (off buf (128 * w)) (vs w)) ∧ ∑ w ∈ Finset.range T, (vs w).getD 0 = ((List.range ((p.length + 2048 - 1) / 2048)).map (dotChunk p eq)).sum

/-- The job. -/
def job58 [Kraken.Labels] (m0 : MachineData) (n : Nat) : Job := ⟨fr m0 960, addrOf recReduceVtableLabel, (n + 2048 - 1) / 2048, Kraken.label! recDrainLabel⟩

/-- What the dispatch itself changes, for the body's facts at its end. -/
abbrev Left58 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (own : List (BitVec 64 × Nat)) (buf : BitVec 64) (s e : MachineData) : Prop :=
  ∃ J End Hl, DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own recFrame 8 site58 J End Hl (InRange buf (128 * T)) s e

end

public section

section
variable [Host] {rt : Runtime} {S Sd Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kt : Nat} {buf pp ep : BitVec 64} {p eq : List E} {st c : MachineState}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem reduce_mem : (recReduceVtableLabel, recDrainLabel) ∈ whirVtables := by heavy_decide

theorem vt_mem [Kraken.Labels] : (addrOf recReduceVtableLabel, vtableCall + 8) ∈ vtableRegions (dispatchVtables (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables)) :=
  List.mem_map.mpr ⟨(recReduceVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ reduce_mem)), rfl⟩, rfl⟩

/-- **The read-only data of the site and `IN_TASK`**, from the entry. -/
theorem siteRo58 (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : SiteRo S σ T pool wp tb cell sc taken a.ps m0 site58.vt (Kraken.label! recDrainLabel) := by
  have hm := reduce_mem
  have hvt : site58.vt = recReduceVtableLabel := rfl
  rw [hvt]
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf recReduceVtableLabel) vtableCall (Kraken.label! recDrainLabel) := hc.2.2.2.2.2.2.1 (recReduceVtableLabel, recDrainLabel) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf recReduceVtableLabel, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ vt_mem))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

theorem jb_bytes (hS : recFrame + 8 ≤ S) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hp : ∀ x, InRange pp (24 * p.length) x → InRegions own1 x) (he : ∀ x, InRange ep (24 * eq.length) x → InRegions own1 x) (q : BitVec 64)
    (hq : jb58 (prm58 m0 T cell buf pp ep p eq) q) : (FrLow m0 recFrame q ∧ ¬ FrW site58 (rspOf m0 - BitVec.ofNat 64 recFrame) q) ∨ InRegions ((buf, 128 * T) :: own1) q ∨ InRegions sumRo q := by
  have up : ∀ {x}, InRegions own1 x → InRegions ((buf, 128 * T) :: own1) x := fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩
  rcases hq with (⟨r, hr, hx⟩ | hx | hx | hx | hx) | hx
  · rw [rd_env] at hr
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hr
    have hr' := H.rsp
    have hrf : recFrame = 7816 := rfl
    have fn : ∀ o, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun o ho ↦ by
      unfold fr
      rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
    have hb : ∀ x ∈ sumFr, 400 ≤ x.1 ∧ x.1 + x.2 + 48 ≤ recFrame := by decide
    obtain ⟨b1, b2⟩ := hb x hx'
    rw [inRange_iff (by rw [fn _ (by omega)]; omega), fn _ (by omega)] at hx
    refine .inl ⟨by unfold FrLow; omega, fun ⟨y, hy, hin⟩ ↦ ?_⟩
    have hy' : y = (40, 4) ∨ y = (224, 8) := by simpa [site58] using hy
    have e : (rspOf m0 - BitVec.ofNat 64 recFrame + BitVec.ofNat 64 y.1).toNat = (rspOf m0).toNat - recFrame + y.1 := fn y.1 (by rcases hy' with rfl | rfl <;> decide)
    rw [inRange_iff (by rw [e]; rcases hy' with rfl | rfl <;> simp only <;> omega), e] at hin
    rcases hy' with rfl | rfl <;> simp only at hin <;> omega
  · exact .inr (.inr ⟨_, List.mem_cons_self, hx⟩)
  · exact .inr (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hx⟩)
  · exact .inr (.inl (up (hp q hx)))
  · exact .inr (.inl (up (he q hx)))
  · exact .inr (.inl ⟨_, List.mem_cons_self, hx⟩)

/-- **The job on the pool**, from the test of `POOL` to the end of the dispatch. -/
theorem sum_pool (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h16 : (tabA : BitVec 64).toNat % 16 = 0) (hhole : HoleOff rt) (hpl : Placed recCode k)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 112 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hT : 2 ≤ T)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' ((buf, 128 * T) :: own1) m1) (hnew : (buf, 128 * T) ∉ own1) (L : Lead m0 recFrame tb m1 st.data)
    (hal : buf.toNat % 128 = 0) (hw : SumWords m0 T buf pp ep p eq st.data) (hp : Held own1 pp (24 * p.length)) (he : Held own1 ep (24 * eq.length)) (hle : p.length ≤ eq.length) (hp0 : 0 < p.length)
    (hz : ∀ i < T, WordAt st.data.dmem (off buf (128 * i)) 8 0) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (rbx : (reg st.data .rbx).toNat = (p.length + 2048 - 1) / 2048) (hpc : st.pc = Host.addrOf (k + 2960)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + 3072) ∧ reg e.data .rbp = itAt tb ∧ reg e.data .r14 = reg st.data .r14 ∧ reg e.data .r15 = reg st.data .r15 ∧
      Left58 rt S σ T pool wp tb cell sc taken a.ps m0 ((buf, 128 * T) :: own1) buf st.data e.data ∧ SlotsSum T buf p eq e.data.dmem) st := by
  have H := home_of hE hI htb
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hi := rec_in hE hI htb h16 h hnew L (by omega) (Nat.le_refl _) (by omega) hal hw hp he hle hp0 hz
  have hpc' := rec_places (cell := cell) (pp := pp) (ep := ep) (p := p) (eq := eq) h
  have a1 := held_apart h hnew hp hw.rows.1 (by omega) (by omega)
  have a2 := held_apart h hnew he hw.eqs.1 (by omega) (by omega)
  have hlt : 24 * p.length < 2 ^ 64 := by have := hw.rows.1; unfold NoWrap at this; omega
  have hen : Kraken.label! recDrainLabel = Host.addrOf kt := hpt.label (j := 0) rfl
  let P := prm58 m0 T cell buf pp ep p eq
  have hok : (tasksOf P).Ok T (job58 m0 p.length).tasks (jb58 P) st.data.dmem := ProverX64V3Clmul.Whir.RecDrain.ok hi hpc'
  have B : SlotsBody site58 rt T sc.tbs cell m0 recFrame Sd ((buf, 128 * T) :: own1) sumRo (job58 m0 p.length) (jb58 P) (slotsOf P) (fun _ ↦ rdB P) (tasksOf P).W (tasksOf P).Q (fun _ ↦ 1) (InRange buf (128 * T)) st.data := by
    refine ⟨rfl, rfl, rbx.symm, by show (p.length + 2048 - 1) / 2048 < _; omega, jb_bytes (by omega) H a1.2 a2.2, fun _ _ _ hq ↦ .inl hq, fun c q hc hq ↦ ?_, fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩,
      ⟨fun _ _ ↦ False, .none, fun short ↦ @rec_run (Host.because short) _ _ _ _ _ _ _ _ _ _ hpt rfl hen rfl hbud (hi.because short) hpc'⟩, hok.use, fun _ _ _ hq ↦ hq.1⟩
    have hq : InRange buf (128 * T) q := hq.elim (fun hq ↦ ProverX64V3Clmul.Whir.RecDrain.slot_sub (P := P) hc.2.2 hq) fun ⟨_, _, hq⟩ ↦ hq.elim
    exact ⟨.inr hq, hq⟩
  refine (disp_slots H h (args_of hE hI) site58_ok hpl (siteRo58 hE hI) ((ro_of hE hI).sub sumRo_sub) L (by decide) (by decide) hS hT (by decide) (by decide) (fun _ hx ↦ (nomatch hx)) (by omega) hd hhole B hpc).mono
    fun e ⟨e1, e2, D⟩ ↦ ⟨e1, ?_, e2 (.r14, .kept) (by simp [site58]), e2 (.r15, .kept) (by simp [site58]), ⟨_, _, _, D⟩, ?_⟩
  · refine (e2 (.rbp, .rel 8) (by simp [site58])).trans ?_
    show BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 8) 8) = _
    rw [w8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨m', d, σ1, l1, ⟨cs, ht, hv⟩, -, -, d3⟩ := D.run
    exact ⟨fun w ↦ claimsSum P (cs.filter (·.worker == w)), fun w hw ↦ optE_keep (hv w hw) fun q hq ↦ d3 q (.inr (ProverX64V3Clmul.Whir.RecDrain.slot_sub (P := P) hw hq)), slots_total (P := P) ht fun _ _ ↦ rfl⟩

/-- **The job by the body itself**, from the trampoline's entry `c` to its return: one claim of all chunks, in the first slot. -/
theorem sum_lone (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h16 : (tabA : BitVec 64).toNat % 16 = 0)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hplt : PltJmp "__tls_get_addr") (htls : TlsGetAddrSpec rt Sr tb) (hSr : Sr + 112 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S)
    (h0 : 0 < T) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' ((buf, 128 * T) :: own1) m1) (hnew : (buf, 128 * T) ∉ own1) (L : Lead m0 (recFrame + 8) tb m1 { c.data with regs := m1.regs })
    (hal : buf.toNat % 128 = 0) (hw : SumWords m0 T buf pp ep p eq c.data) (hp : Held own1 pp (24 * p.length)) (he : Held own1 ep (24 * eq.length)) (hle : p.length ≤ eq.length) (hp0 : 0 < p.length)
    (hz : ∀ i < T, WordAt c.data.dmem (off buf (128 * i)) 8 0) (hsp : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (hdf : c.data.df = false) (rdi : reg c.data .rdi = fr m0 960) (rsi : (reg c.data .rsi).toNat = 0)
    (rdx : (reg c.data .rdx).toNat = (p.length + 2048 - 1) / 2048) (hpc : c.pc = Kraken.label! recDrainLabel) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = retOf c.data ∧ (∀ r, calleeSaved r = true → reg e.data r = reg c.data r) ∧
      Left58 rt S σ T pool wp tb cell sc taken a.ps m0 ((buf, 128 * T) :: own1) buf { c.data with regs := m1.regs } e.data ∧ SlotsSum T buf p eq e.data.dmem) c := by
  have H := home_of hE hI htb
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hw' : SumWords m0 T buf pp ep p eq { c.data with regs := m1.regs } := ⟨hw.w960, hw.w968, hw.w3136, hw.w3144, hw.w3152, hw.w1504, hw.w400, hw.w408, hw.w504, hw.w512, hw.w2112, hw.w2120, hw.rows, hw.eqs⟩
  have hi := rec_in hE hI htb h16 h hnew L (by omega) (by omega) h0 hal hw' hp he hle hp0 hz
  have a1 := held_apart h hnew hp hw.rows.1 (by omega) h0
  have a2 := held_apart h hnew he hw.eqs.1 (by omega) h0
  have hmem : (buf, 128 * T) ∈ (buf, 128 * T) :: own1 := List.mem_cons_self
  have bw : NoWrap buf (128 * T) := (own_live h hmem).2.1
  have hcw : NoWrap cell 8 := h.ready.1.2.2.2.2.2.1
  have hcell : cell = tb + dtpA := by rw [← htb]; exact h.ready.1.2.2.2.2.1
  have hca : Apart cell 8 buf (128 * T) := Fragment.apart_of_disjoint (by decide) (by omega) hcw bw fun x h1 h2 ↦ h.own_pool H hmem h2 (.inl (.inr (.inr (.inr (.inl h1)))))
  let P := prm58 m0 T cell buf pp ep p eq
  have ht0 : 0 < (p.length + 2048 - 1) / 2048 := by omega
  have hsub : ∀ {w q}, w < T → InRange (P.slot w) 32 q → InRange buf (128 * T) q := fun hw hq ↦ ProverX64V3Clmul.Whir.RecDrain.slot_sub (P := P) hw hq
  have jb : ∀ q, ProverAsm.Whir.X64.RecDrain.RecDrainJ T (fr m0 960) (fr m0 3136) (fr m0 1504) (fr m0 400) (fr m0 496) (fr m0 2104) cell buf pp ep p eq q → jb58 P q ∨ InRange cell 8 q := fun q hq ↦ by
    rcases hq with ⟨r, hr, hx⟩ | hx | hx | hx | hx | hx
    · rw [show ProverAsm.Whir.X64.RecDrain.envRegions (fr m0 960) (fr m0 3136) (fr m0 1504) (fr m0 400) (fr m0 496) (fr m0 2104) cell = ProverX64V3Clmul.Whir.RecDrain.rdEnv P ++ [(cell, 8)] from rfl] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact .inl (.inl (.inl ⟨r, hr, hx⟩))
      · rw [List.mem_singleton.mp hr] at hx
        exact .inr hx
    · exact .inl (.inl (.inr (.inl hx)))
    · exact .inl (.inl (.inr (.inr (.inl hx))))
    · exact .inl (.inr hx)
    · exact .inl (.inl (.inr (.inr (.inr (.inl hx)))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr hx)))))
  have slotJ : ∀ {w q}, w < T → InRange (P.slot w) 32 q → ProverAsm.Whir.X64.RecDrain.RecDrainJ T (fr m0 960) (fr m0 3136) (fr m0 1504) (fr m0 400) (fr m0 496) (fr m0 2104) cell buf pp ep p eq q := fun hw hq ↦ .inr (.inr (.inr (.inl (hsub hw hq))))
  -- The claim writes the first slot only.
  have out : ∀ (d : DataMem) q, ¬ InRange (P.slot 0) 32 q → (recDrainEff buf p eq ⟨0, (p.length + 2048 - 1) / 2048, 0⟩ d).get? q = d.get? q := fun d q hq ↦ by
    unfold recDrainEff
    rw [ite_eq_left ht0]
    refine ProverAsm.Whir.X64.RecDrain.put_out fun i hi he ↦ hq ?_
    rw [ProverAsm.Whir.X64.RecDrain.optBytes_length] at hi
    rw [← he]
    exact inRange_lt' hi
  refine (lone_to (ts := sumRo) (C := site58) (job := job58 m0 p.length) (Wr := InRange buf (128 * T)) H h (args_of hE hI) (siteRo58 hE hI) ((ro_of hE hI).sub sumRo_sub) L (by decide) (by decide) hS (by decide)
    (recDrainSpecTo (Stp := fun _ ↦ False) (vt := addrOf recReduceVtableLabel) hpt hplt htls hcell hSr) h0 ht0
    (fun q hq ↦ (jb q hq).elim (fun hq ↦ (jb_bytes (by omega) H a1.2 a2.2 q hq).imp_right (Or.imp_right .inl)) fun hq ↦ .inr (.inr (.inr hq))) (fun q hq ↦ ⟨_, hmem, hq⟩)
    (fun d q hq ↦ out d q fun hx ↦ hq (hsub h0 hx)) (hi.inv cell hcw hca) hsp hdf rdi rsi rdx hpc).mono fun e ⟨e1, e2, D⟩ ↦ ⟨e1, e2, ⟨_, _, _, D⟩, ?_⟩
  obtain ⟨m', d, -, -, hv, d1, -, d3⟩ := D.run
  have ht : Tiles T 0 ((p.length + 2048 - 1) / 2048) [⟨0, (p.length + 2048 - 1) / 2048, 0⟩] := ⟨rfl, ht0, Nat.le_refl _, h0, Nat.le_refl _⟩
  refine ⟨fun w ↦ claimsSum P ([⟨0, (p.length + 2048 - 1) / 2048, 0⟩].filter (·.worker == w)), fun w hw ↦ ?_, slots_total (P := P) ht fun _ _ ↦ rfl⟩
  have m0w : OptEAt m'.dmem (P.slot w) none := optE_keep (hi.empty w hw) fun q hq ↦ d1 q (slotJ hw hq)
  have ev : ∀ q, InRange (P.slot w) 32 q → e.data.dmem.get? q = (recDrainEff buf p eq ⟨0, (p.length + 2048 - 1) / 2048, 0⟩ m'.dmem).get? q := fun q hq ↦ (d3 q (slotJ hw hq)).trans (hv q (slotJ hw hq))
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨x, hx⟩ := ProverX64V3Clmul.Whir.RecDrain.slotSum_some p eq none ht0
    show OptEAt _ (P.slot 0) (ProverAsm.Whir.X64.RecDrain.slotSum p eq none 0 ((p.length + 2048 - 1) / 2048))
    rw [hx]
    refine ProverX64V3Clmul.Whir.RecDrain.optE_of_bytes fun i hi' ↦ ?_
    have hi'' : i < 32 := by rwa [ProverAsm.Whir.X64.RecDrain.optBytes_length] at hi'
    refine (ev _ (inRange_lt' hi'')).trans ?_
    unfold recDrainEff
    rw [ite_eq_left ht0]
    show (ProverAsm.Whir.X64.RecDrain.putBytes m'.dmem (P.slot 0) (ProverAsm.Whir.X64.RecDrain.optBytes (ProverAsm.Whir.X64.RecDrain.slotSum p eq (ProverAsm.Whir.X64.RecDrain.optOf m'.dmem (P.slot 0)) 0 _))).get? _ = _
    rw [ProverX64V3Clmul.Whir.RecDrain.optOf_at m0w, hx]
    exact ProverAsm.Whir.X64.RecDrain.put_in (by rw [ProverAsm.Whir.X64.RecDrain.optBytes_length]; decide) hi'
  · have hnil : ([⟨0, (p.length + 2048 - 1) / 2048, 0⟩] : List Claim).filter (·.worker == w) = [] := by simp [Ne.symm hw0]
    show OptEAt _ (P.slot w) (claimsSum P _)
    rw [hnil]
    refine optE_keep m0w fun q hq ↦ (ev q hq).trans (out _ q fun hx ↦ ?_)
    have bw' : buf.toNat + 128 * T ≤ 2 ^ 64 := bw
    have e1 : (P.slot w).toNat = buf.toNat + 128 * w := toNat_add_ofNat _ _ (by show buf.toNat + 128 * w < _; omega)
    have e2 : (P.slot 0).toNat = buf.toNat + 128 * 0 := toNat_add_ofNat _ _ (by show buf.toNat + 128 * 0 < _; omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at hq
    rw [inRange_iff (by rw [e2]; omega), e2] at hx
    omega

end

#guard_axioms sum_pool
#guard_axioms sum_lone

end

end ProverAsm.Whir.Rec.Commit
