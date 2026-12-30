module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OkWrite
public import ProverX64V3Clmul.Execute.ExecOnce.CallState
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the return of the run (1229 to 1230, 1249 to 1250)

`segments::run` and `walk::<Mem>` leave the runtime with new blocks and the objects' words new. The caller's lanes' buffer, a live
block of the entry, may be freed and used again: its bytes are the set `X` of the cuts after the run.

- `XRegs`: `X` is off the regions of the cuts that the function only reads; `regs_offX`: off all of them;
- `RunSite`: the two cuts of such a call;
- **`run_back`**: at the cut after the call, the runtime with the blocks that the run left and those that it did not take, and the
  `Run`'s and the `Mem`'s words in the ghosts 180 to 232 (`RunWds`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)
open ProverX64V3Clmul.Execute.WalkMem (WalkW)

@[expose] public section

/-- `X` is off the program's bytes, the public input, the GOT slots and the two label regions. -/
structure XRegs [Kraken.Labels] (c : Call) (X : BitVec 64 → Prop) : Prop where
  prog : ∀ a, X a → ¬InRange c.prog 216 a
  pub : ∀ a, X a → ¬InRange c.pub 48 a
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬X (gotAddr l + BitVec.ofNat 64 i)
  table : ∀ a, X a → ¬InRange (addrOf anon15) 32 a
  lcpi : ∀ a, X a → ¬InRange (addrOf lcpi0) 16 a

/-- **The cuts `A` and `B` of a call of the run**, `S` the leaf to it, `i` its return. -/
structure RunSite (A B : Cut2) (S : SState) (i : Nat) : Prop where
  ars : A.rs = rs2
  alb : A.labels = labels2
  abd : A.bounds = frameAl
  adt : A.dirty = lim0
  brs : B.rs = rs2
  bbd : B.bounds = frameAl
  bdt : B.dirty = retD
  bal : B.aliases = []
  bws : B.words = wSeg
  bi : B.i = i
  call : callOk2 [] [] segRes A B 12 S limE segClim [] = true

end

public section

/-- `segments::run`'s call. -/
theorem site_seg : RunSite c1216 c1230 wv1216.S2 1230 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ok_c1216.2.2⟩

/-- `walk::<Mem>`'s call. -/
theorem site_walk : RunSite c1241 c1250 wv1241.S0 1250 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ok_c1241⟩

/-- The ranges of the run's call lie in the return's. -/
theorem seg_lims : (lim0 ++ limE ++ segClim).all (fun q ↦ retD.any fun r ↦ r.1 == q.1 && decide (r.2.1 ≤ q.2.1) &&
    decide (q.2.2 ≤ r.2.2)) = true := by decide

theorem segRes_ge : ∀ q ∈ segRes, 180 ≤ q.2.2 := by decide

/-- The ghosts below the run's words are kept over the call. -/
theorem gC_low [Kraken.Labels] {E : Env} {d2 : MachineData} {j : Nat} (hj : j < 180) : gC [] [] segRes E d2 j = E.vars j := by
  have h : segRes.find? (fun q ↦ q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    have := segRes_ge q hq
    simp only [beq_iff_eq] at he
    omega
  unfold gC
  rw [h]
  rfl

variable [Host] {k : Nat} {c : Call} {D X R K : BitVec 64 → Prop} {Lr : Others} {g : Nat → BitVec 64}
  {st st1 st2 : MachineState}

/-- **`X` is off every region of a cut of the call.** -/
theorem regs_offX (hX : XOff c X R) (hr : XRegs c X) (he : Entry c) {A : Cut2} (hrs : A.rs = rs2) (hlb : A.labels = labels2)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) : ∀ i < n, ¬X (b + BitVec.ofNat 64 i) := by
  have hbase := Env.base_eq hb
  have hlab : ∀ (l : Label) (j : Nat), labels2.lookup l = some j → (A.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h ↦ hA.m.labels _ _ (by show A.labels.lookup _ = _; rw [hlb]; exact h)
  have hreg : (A.envAt k g st.data).regions = rs2.map fun p ↦ (g p.1, p.2) := by
    show A.regions g = _
    rw [Cut.regions, hrs]
  rw [hreg] at hb
  simp only [rs2, baseRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hb
  have hfx := hA.fixed
  intro i hi hx
  match r, hb, hbase with
  | 0, hb, _ =>
    cases hb
    rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl] at hx
    exact hX.stack _ hx (he.ok.frame_scratch (ProverX64V3Clmul.Hints.inRange_off0 hi))
  | 1, hb, _ => cases hb; rw [hfx.regs .rdi] at hx; exact hX.res _ hx (ProverX64V3Clmul.Hints.inRange_off0 hi)
  | 2, hb, _ => cases hb; rw [hfx.regs .rsi] at hx; exact hr.prog _ hx (ProverX64V3Clmul.Hints.inRange_off0 hi)
  | 3, hb, _ => cases hb; rw [hfx.regs .r8] at hx; exact hr.pub _ hx (ProverX64V3Clmul.Hints.inRange_off0 hi)
  | 4, hb, _ => cases hb; rw [hfx.regs .r9] at hx; exact hX.vec _ hx (ProverX64V3Clmul.Hints.inRange_off0 hi)
  | 5, hb, h => cases hb; rw [← h, hlab (gotLabel "malloc") 5 (by decide)] at hx; exact hr.got "malloc" (by decide) i hi hx
  | 6, hb, h => cases hb; rw [← h, hlab (gotLabel "calloc") 6 (by decide)] at hx; exact hr.got "calloc" (by decide) i hi hx
  | 7, hb, h => cases hb; rw [← h, hlab (gotLabel "free") 7 (by decide)] at hx; exact hr.got "free" (by decide) i hi hx
  | 8, hb, h => cases hb; rw [← h, hlab (gotLabel "memcpy") 8 (by decide)] at hx; exact hr.got "memcpy" (by decide) i hi hx
  | 9, hb, h => cases hb; rw [← h, hlab (gotLabel "bcmp") 9 (by decide)] at hx; exact hr.got "bcmp" (by decide) i hi hx
  | 10, hb, h =>
    cases hb; rw [← h, hlab anon15 10 (by decide)] at hx; exact hr.table _ hx (ProverX64V3Clmul.Hints.inRange_off0 hi)
  | 11, hb, h =>
    cases hb; rw [← h, hlab lcpi0 11 (by decide)] at hx; exact hr.lcpi _ hx (ProverX64V3Clmul.Hints.inRange_off0 hi)
  | _ + 12, hb, _ => simp at hb

/-- **A cut before the run with the lanes' bytes `X`** in its outer memory. -/
theorem AtD.toX (hD : ∀ a, D a → c.fr.Heapish a) {A : Cut2} (hbn : A.born = []) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtD k c D A P g st)
    (hXr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n, ¬X (b + BitVec.ofNat 64 i)) : AtX k c X A P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept.mono_rt fun _ h ↦ .inl h, fun a ha ↦ hA.frame a fun h ↦ ha ?_,
    fun r b n hb hn i hi h ↦ h.elim (hA.outer r b n hb hn i hi) (hXr r b n hb i hi), fun r hr ↦ ?_, hA.p⟩
  · rcases h with h | (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inl (hD a h))
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr h))
  · rw [hbn] at hr
    exact absurd hr List.not_mem_nil

/-- **The words after the run**, in the ghosts. -/
theorem runWds_of {B : Cut2} (hw : B.words = wSeg) (hrs : B.rs = rs2) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtX k c X B P g st) : RunWds c g st.data.dmem := fun q hq i hi ↦ by
  have hw' : (⟨0, q.1, 8, .var q.2⟩ : Write) ∈ B.words := by
    rw [hw]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun q : Nat × Nat ↦ (⟨0, q.1, 8, .var q.2⟩ : Write)) hq)
  have h1 := hA.m.known _ hw' i hi
  rw [show (B.envAt k g st.data).base 0 = c.fr.base from
    (env_bases (more := []) (hrs.trans (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)] at h1
  rw [addr_add]
  exact h1

/-- **The return of the run**: `d2 = st2.data` is what the callee left from the call's state `st1`, at the runtime state `σ''`,
which has the blocks `bl1` for the function (`hrtx`). -/
theorem run_back (he : Entry c) (hl : EoLabs c) {A B : Cut2} {S : SState} {i : Nat} (hs : RunSite A B S i)
    (hbn : A.born = []) (hD : ∀ a, D a → c.fr.Heapish a)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {F L : List Region}
    (hX : XOff c (InRegions L) R) (hXr : XRegs c (InRegions L)) (hm : Match (A.envAt k g st.data) S st1.data)
    (hd : SegIn c st.data st1.data) {σ' σ'' : RtState} {B0 bl1 : List Region} (hrt : c.fr.RtNow σ' B0 st1.data)
    (hb : CallBlks c B0 F L) (hpc : st2.pc = Host.addrOf (k + i)) (hsp : rspOf st2.data = rspOf st1.data + 8#64)
    (hdf : st2.data.df = false)
    {rt2 : Runtime} (hpost : RtPostRel rt2 c.S σ' σ'' (WalkW st1.data (F ++ L)) (InRegions (F ++ L)) st1.data st2.data)
    (hrtx : RtX c (InRegions L) Lr σ'' bl1 st2.data) :
    ∃ g2, AtX k c (InRegions L) B (PG c (InRegions L) Lr K g2 st2.data bl1) g2 st2 ∧ RunWds c g2 st2.data.dmem ∧
      ∀ j < 180, g2 j = g j := by
  have hgl : ∀ j < 180, gC [] [] segRes (A.envAt k g st.data) st2.data j = g j := fun j hj ↦ gC_low hj
  have hAX := AtD.toX hD hbn hA fun r b n hr ↦ regs_offX hX hXr he hs.ars hs.alb hA hr
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkm : KeptRel c.fr.rel c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hsrc : ∀ a, InRegions (F ++ L) a → c.fr.Heapish a ∨ InRegions L a := by
    rintro a ⟨b, hb', hin⟩
    rcases List.mem_append.mp hb' with h | h
    · obtain ⟨j, hj, rfl⟩ := inRange_addr hin
      exact .inl (hrt.heapish (hb.sub b h) j hj)
    · exact .inr ⟨b, h, hin⟩
  have hout : ∀ a, c.fr.Heapish a ∨ InRegions L a → (c.fr.Out a ∨ InRegions L a) ∨ Unm c.m0 a := fun a h ↦ by
    rcases h with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inr h
    · exact .inl (.inr h)
  have hnone : ∀ a, (st1.data.dmem.get? a).isNone → c.fr.Heapish a := fun a h ↦ by
    rcases hkm.isNoneRt h with h | h
    · exact .inl h
    · exact .inr h
  have hB : AtX k c (InRegions L) B (PG c (InRegions L) Lr K (gC [] [] segRes (A.envAt k g st.data) st2.data) st2.data bl1)
      (gC [] [] segRes (A.envAt k g st.data) st2.data) st2 := by
    refine At2.call_result (Qc := fun _ d ↦ d = st2.data) (Rc := c.fr.rtFoot σ' st1.data (InRegions (F ++ L))) hAX hm hs.bi
      hs.call hpc hsp rfl fun st3 e ↦ ?_
    rw [e]
    refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr j hj h ↦ ?_,
        KeptOff.map_rt (f := fun R a ↦ c.fr.rtFoot σ' st1.data (InRegions (F ++ L)) a ∧ (R a ∨ Unm c.m0 a)) hpost.1.2
          fun a h ↦ ?_, hpost.1.1⟩, (fun x hx ↦ by cases hx),
      fresh2_none (by rw [hs.brs]; exact Nat.le_refl _), (fun q hq ↦ by rw [hs.bal] at hq; cases hq), ?_, fun a ha ↦ ?_,
      hdf, ⟨σ'', hrtx⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · obtain ⟨Y, hY, hin⟩ := h
        rcases List.mem_append.mp hY with hY | hY
        · refine .inl ?_
          rw [hd.rdi, hd.rdx, hd.rcx, hd.r8] at hY
          have h0 : (A.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := by
            show (A.regions g)[0]? = _
            rw [Cut.regions_get, hs.ars]
            show some (g 17, _) = _
            rw [show g 17 = c.fr.base from hA.fixed.base_eq.trans rfl]
          have h4 : (A.envAt k g st.data).regions[4]? = some (c.vec, 24) := by
            show (A.regions g)[4]? = _
            rw [Cut.regions_get, hs.ars]
            show some (g Reg64.r9.idx, _) = _
            rw [hA.fixed.regs .r9]
          have win : ∀ {o n : Nat}, (0, o, o + n) ∈ segClim → o + n ≤ 2904 → InRange (c.fr.base + BitVec.ofNat 64 o) n a →
              InLim (A.envAt k g st.data) segClim a := fun {o n} hq hle hin ↦ by
            obtain ⟨j, hj, rfl⟩ := inRange_addr hin
            refine ⟨_, hq, _, _, h0, ?_⟩
            have := frame_off he (o := o + j) (by show _ ≤ 2904; omega)
            rw [addr_add, this]
            dsimp only
            omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl | rfl | rfl
          · exact win (o := 216) (n := 104) (by decide) (by decide) hin
          · exact win (o := 1496) (n := 768) (by decide) (by decide) hin
          · exact win (o := 808) (n := 288) (by decide) (by decide) hin
          · obtain ⟨j, hj, rfl⟩ := inRange_addr hin
            refine ⟨(4, 0, 24), by decide, _, _, h4, ?_⟩
            have := range_of_addr he.vec.2.1 hj
            dsimp only
            omega
        · exact .inr (.inl (.inr (.inr (.inl ⟨Y, hY, hin⟩))))
      · exact .inr (.inl (.inr (.inr (.inr h))))
    · rcases h with h | h | h | h
      · exact hout a (.inl (hrt.own a h))
      · exact .inl (.inl (he.ok.scratch_out hd.rsp h))
      · exact hout a (hsrc a h)
      · exact hout a (.inl (hnone a h))
    · have hcl := rs2_clean he hl hs.ars hs.alb hA hr
      have hnx := regs_offX hX hXr he hs.ars hs.alb hA hr j hj
      have hs' : c.fr.Heapish (b + BitVec.ofNat 64 j) ∨ InRegions L (b + BitVec.ofNat 64 j) ∨ c.fr.Out (b + BitVec.ofNat 64 j) := by
        rcases h with h | h | h | h
        · exact .inl (hrt.own _ h)
        · exact .inr (.inr (he.ok.scratch_out hd.rsp h))
        · exact (hsrc _ h).imp_right .inl
        · exact .inl (hnone _ h)
      rcases hs' with h | h | h
      · exact Fr.heapish_not_clean h hcl hj rfl
      · exact hnx h
      · exact hcl.2.2 j hj h
    · have h' : c.fr.Heapish a ∨ InRegions L a := h.elim (fun h ↦ .inl (hrt.own a h)) (hsrc a)
      refine ⟨h.elim .inl fun h ↦ .inr (.inr (.inl h)), ?_⟩
      rcases h' with (h | h) | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rw [hs.bbd]
      exact frameAl_carry (A := A) (mA := []) (mB := []) (hs.ars.trans (List.append_nil _).symm)
        (hs.brs.trans (List.append_nil _).symm) (hgl 17 (by decide)) (hgl 156 (by decide))
        fun q hq ↦ hA.m.bounds q.1 q.2 (by show q ∈ A.bounds; rw [hs.abd]; exact hq)
    · rw [hs.bdt]
      rw [hs.adt] at ha
      refine (ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)]) hs.ars hs.brs (fun q hq ↦ hgl _ ?_)
        seg_lims)).imp_right .inl
      have : ∀ q ∈ baseRs, q.1 < 180 := by decide
      exact this q hq
  exact ⟨_, hB, runWds_of hs.bws hs.brs hB, hgl⟩

#guard_axioms run_back

end

end ProverX64V3Clmul.Execute.ExecOnce
