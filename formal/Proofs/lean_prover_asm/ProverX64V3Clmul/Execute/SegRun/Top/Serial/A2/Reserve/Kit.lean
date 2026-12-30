module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.KitCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts

/-!
# `Mem::reserve` (x86-64): its steps' frame

The reserve's turns change the objects, so `Since` (`Px.In`) does not hold inside one. `Px` still names the call, the ghosts
and where the turn starts:

- `Px.edge`: a leaf at a template with windows, the cut's facts any;
- `Px.Taken`: bytes that a turn may give to the runtime: no template has them, and the call may lose them;
- `Px.callT`: a call that gives the runtime such bytes, the cut's facts any.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (base_ro)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (regions_of)

@[expose] public section

/-- **Bytes `T` that the steps may give to the runtime**: none of the templates' base regions, and each the runtime's,
    an object's
old one or no data memory at the call's entry. -/
structure Px.Taken [Host] {fx : Nat → Bool} (X : Px fx) (T : BitVec 64 → Prop) : Prop where
  base : ∀ r ∈ Top.baseRegions X.c, ∀ a, InRange r.1 r.2 a → ¬ T a
  rel : ∀ a, T a → X.c.relB a ∨ Unm X.c.m0 a

end

public section

variable [Host] {fx : Nat → Bool} {X : Px fx} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' st1 : MachineState} {A B : Cut2} {σ : RtState}

/-- **A leaf at a template with the windows `ws`**: it writes the stack (`limF`), covered by the template's dirty ranges, and
outer memory. -/
theorem Px.edge (hX : X.Ok) (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH A P g st X.c.rel) {ws : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ ws) {ro : List Nat} (hro : B.ro = baseRo ++ ro) (hborn : ∀ i < ws.length, 13 + i ∈ B.born)
    (hbd : B.bounds = spillAligned ++ []) {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (X.c.k + B.i)) {σs : List (Nat × Sym)} {lim limF : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B 13 S lim = true) (hcv : (A.dirty ++ limF).all (covered σs [] A B) = true)
    (hlim : ∀ q ∈ lim, q ∈ limF ∨ ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → Out X.c p)
    (hg' : BaseG X.c X.it (gOf σs (A.envAt X.c.k g st.data)))
    (hW : Wins X.c st'.data.dmem B.ro (ws.map fun q ↦ (gOf σs (A.envAt X.c.k g st.data) q.1, q.2)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) =
      (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σs (A.envAt X.c.k g st.data)) st'.data) :
    At2 X.c.k X.c.m0 frameSize (Out X.c) NoH B P' (gOf σs (A.envAt X.c.k g st.data)) st' X.c.rel := by
  have hB : ∀ r < 13, (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).regions[r]? =
      (Top.baseRegions X.c)[r]? := fun r hr ↦ base_get hg' hrs hr
  refine hA.next_out hm hpc hok (hW.fresh hg' hrs hro hborn) hal (fun q hq ↦ ?_) (fun a h ↦ ?_) hP
  · rw [hbd, List.append_nil] at hq
    exact spill_ok hg' hX.layout ((hB 0 (by decide)).trans rfl) ((hB 10 (by decide)).trans rfl)
      ((hB 11 (by decide)).trans rfl) q hq
  · have hc : InLim (A.envAt X.c.k g st.data) (A.dirty ++ limF) a →
        InLim (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) B.dirty a := fun h ↦
      (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcv (fun _ h ↦ h) a (.inl h)).elim id
        False.elim
    rcases h with h | h
    · rcases inLim_append.mp h with h | ⟨q, hq, h⟩
      · exact .inl (hc (inLim_append.mpr (.inl h)))
      · rcases hlim q hq with hq' | hq'
        · exact .inl (hc (inLim_append.mpr (.inr ⟨q, hq', h⟩)))
        · exact .inr (.inr (hq' a ⟨q, List.mem_singleton_self _, h⟩))
    · exact False.elim h

/-- **A call between two templates without windows**, the runtime at `σ` where it is made, which owns bytes `T` only, as
is what is unmapped there: it writes `clim` for its caller and gets bytes `T`. -/
theorem Px.callT (hX : X.Ok) (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH A P g st X.c.rel) (hg : BaseG X.c X.it g)
    (hA0 : A.rs = baseRs) (hrs : B.rs = baseRs) (hal : B.aliases = []) (hbd : B.bounds = spillAligned ++ [])
    {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt X.c.k g st.data) X.c.k st1 (.call l B.i)) (hrsp1 : rspOf st1.data = X.c.R - 8#64)
    {T : BitVec 64 → Prop} (hT : X.Taken T) (hown : ∀ a, σ.own a → T a) (hnone : ∀ a, (st1.data.dmem.get? a).isNone → T a)
    {res : List (Reg64 × Nat)} {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 [] res [] A B 13 S lim clim [] = true)
    (hcv : (A.dirty ++ lim ++ clim).all (covered [] (exOf res []) A B) = true) {Stp : MachineState → Prop}
    {Qc : MachineData → Prop}
    (hrun : Eventually (step1 Host.exe) (fun s ↦ (s.pc = retOf st1.data ∧ rspOf s.data = rspOf st1.data + 8#64 ∧ Qc s.data) ∨
      Stp s) ⟨st1.data, Kraken.label! l⟩)
    (hpost : ∀ m2, Qc m2 → ∃ (σ' : RtState) (G Gr : BitVec 64 → Prop),
      RtPostRel X.c.rt (X.c.S + walkFrame) σ σ' G Gr st1.data m2 ∧
      (∀ a, G a → InLim (A.envAt X.c.k g st.data) clim a ∨ T a) ∧ (∀ a, Gr a → T a) ∧
      BaseG X.c X.it (gC [] res [] (A.envAt X.c.k g st.data) m2) ∧ P' (gC [] res [] (A.envAt X.c.k g st.data) m2) m2) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 X.c.k X.c.m0 frameSize (Out X.c) NoH B P'
      (gC [] res [] (A.envAt X.c.k g st.data) st2.data) st2 X.c.rel ∨ Stp st2) st1 := by
  have hL := hX.layout
  have hA0' : A.rs = baseRs ++ [] := by rw [hA0, List.append_nil]
  have hget : ∀ (r : Nat) (b : BitVec 64) (k : Nat), (A.regions g)[r]? = some (b, k) →
      (Top.baseRegions X.c)[r]? = some (b, k) := fun r b k hr ↦ by
    have hl : r < (A.regions g).length := (List.getElem?_eq_some_iff.mp hr).1
    rw [regions_of hg hA0', List.map_nil, List.append_nil, baseRegions_length] at hl
    exact (base_get hg hA0' hl).symm.trans hr
  -- the template's regions are none the callee's
  have hoff : ∀ (r : Nat) (b : BitVec 64) (k : Nat), (A.regions g)[r]? = some (b, k) → ∀ j < k,
      ¬ (σ.own (b + BitVec.ofNat 64 j) ∨ scratch st1.data (X.c.S + walkFrame) (b + BitVec.ofNat 64 j) ∨
        T (b + BitVec.ofNat 64 j)) := by
    intro r b k hr j hj
    have hr' := hget r b k hr
    have ht : ¬ T (b + BitVec.ofNat 64 j) := hT.base _ (List.mem_of_getElem? hr') _ (inRange_off0 hj)
    rintro (h | h | h)
    · exact ht (hown _ h)
    · by_cases hw : r ∈ wIdx
      · exact not_out_of_wIdx hw hr' hj (hX.sofar.out_of_calleeScratch hL hrsp1 h)
      · exact (base_ro hL hX.sofar hX.env hr' hw hj).2 (scratchRet_of_scratch (scratch_callee hrsp1 h))
    · exact ht h
  -- such a byte is outer memory
  have hout : ∀ a, T a → Out X.c a := fun a ha ⟨w, hw, hin⟩ ↦ hT.base w (by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [Top.baseRegions, List.mem_cons, List.not_mem_nil, or_false]
    tauto) a hin ha
  have hk0 : KeptRel X.c.rel X.c.m0.dmem st1.data.dmem := KeptOff.rel fun p hp hm0 ↦ by
    by_contra hc
    have hn : (st1.data.dmem.get? p).isNone := by
      cases hv : st1.data.dmem.get? p with
      | none => rfl
      | some _ => exact absurd (by rw [hv]; rfl) hc
    rcases hT.rel p (hnone p hn) with h | h
    · exact hp h
    · exact isSome_isNone hm0 h
  refine At2.callS (Stp := Stp) (B := B) (H' := NoH) (P' := P') hA hm hpc (Pc := fun m ↦ m = st1.data) (Qc := fun _ m2
      ↦ Qc m2)
    (fun m e ↦ e ▸ hrun) rfl rfl
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (X.c.S + walkFrame) a ∨ T a ∨ (st1.data.dmem.get? a).isNone) hok
    fun st2 hq ↦ ?_
  obtain ⟨σ', G, Gr, hrt, hG, hGr, hg2, hP2⟩ := hpost st2.data hq
  have hk1 : ∀ (r : Nat) (b : BitVec 64) (k : Nat), (A.regions g)[r]? = some (b, k) → ∀ j < k,
      (st1.data.dmem.get? (b + BitVec.ofNat 64 j)).isSome := fun r b k hr j hj ↦
    hm.kept_ro hA.wf _ (hA.wf.mapped r b k hr j hj)
  refine ⟨CallEff.of_rt_give (Gx := T) hrt hk0 (fun a ha ↦ hT.rel a (hown a ha)) (fun _ ha ↦ .inl ha.2)
      (fun _ ha ↦ .inl (hX.sofar.out_of_calleeScratch hL hrsp1 ha)) hG (fun a ha ↦ .inl (hout a ha))
      (fun a ha ↦ ⟨hGr a ha, hT.rel a (hGr a ha)⟩) hk1 hoff,
    (fun q hq ↦ by cases hq), fresh2_none (by rw [hrs]; exact Nat.le_refl _), (fun q hq ↦ by rw [hal] at hq; cases hq),
    Px.bounds0 hX hg2 hrs hbd (fun q hq ↦ absurd hq List.not_mem_nil) st2.data, fun a h ↦ ?_, hP2⟩
  exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv (fun _ h ↦ h) a h).elim .inl
    fun h ↦ .inr (.inl h)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
