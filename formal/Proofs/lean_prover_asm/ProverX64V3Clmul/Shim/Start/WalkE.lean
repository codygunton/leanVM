module

public import ProverX64V3Clmul.Shim.Start.WalkD
import ProverAsm.Heavy

/-!
# `start`'s phase E: `RandomState::new`'s keys and the hint map's reservation

- `keysPre_at`: `RandomState::new`'s precondition at a cut past phase A, from `KeysEntry` at the
  entry: `KEYS`' `tls_index` is one of the statics (`startRo`), so it is as at the entry.
- `call_stepSM`: `call_step` for a callee that also writes the statics memory `SM`.
- `stepE65`: the keys' call, its return at `kR`.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (Op)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverX64V3Clmul.Shim (RtNow TodoOk Ctx)
open ProverAsm.Statement.TranscriptTier (InRegions)

@[expose] public section

section
variable [Host] {c : SC}

/-! ## The statics in memory that agrees on them -/

/-- **`StartStatics` in memory that agrees on the statics.** -/
theorem StartStatics.congr {σ : RtState} {d d' : DataMem} {stk : BitVec 64 × Nat}
    {objs : List (BitVec 64 × Nat)} (h : StartStatics σ d stk objs)
    (hag : AgreeOn d d' (staticsIn d)) : StartStatics σ d' stk objs := by
  obtain ⟨-, hc, hr, hown⟩ := h
  have hgb : Build.X64.gPowBlocks d' = Build.X64.gPowBlocks d :=
    gPowBlocks_congr fun i hi ↦ hag _ (List.mem_append_left _ tablesRegion_mem) i hi
  unfold StartStatics staticsIn
  rw [hgb]
  refine ⟨hc d' hag, fun d'' h'' ↦ hc d'' fun r hr' i hi ↦ (h'' r hr' i hi).trans (hag r hr' i hi),
    hr, fun r hr' ↦ ⟨fun i hi ↦ ?_, (hown r hr').2⟩⟩
  rw [hag r hr' i hi]
  exact (hown r hr').1 i hi

/-- The statics' regions in memory that agrees with the entry's on them. -/
theorem staticsIn_eq {d : DataMem} (hag : AgreeOn c.m0.dmem d (staticsIn c.m0.dmem)) :
    staticsIn d = staticsIn c.m0.dmem := by
  unfold staticsIn
  rw [gPowBlocks_congr fun i hi ↦ hag _ (List.mem_append_left _ tablesRegion_mem) i hi]

/-- `KEYS`' `tls_index` is one of the statics. -/
theorem idx_static : (addrOf keysTlsIndexLabel, 16) ∈ staticsIn c.m0.dmem := by
  simp [staticsIn, staticRegions, startRo]

/-! ## `RandomState::new`'s precondition at a cut -/

/-- **`KeysPre` at a call from a cut past phase A** (RSP the frame's base), from `KeysEntry`. -/
theorem keysPre_at (h : SHyp c) {tb : BitVec 64} (hke : KeysEntry c tb) {σ : RtState}
    {d : MachineData} (hn : RtNow c.rc σ d.dmem) (hk : Kept c.m0.dmem d.dmem)
    (hrsp : rspOf d = c.base) (hag : AgreeOn c.m0.dmem d.dmem (staticsIn c.m0.dmem)) :
    KeysPre c.SM tb σ d c.S := by
  obtain ⟨⟨hmi, hwi, hms, hnws⟩, hnwi, hsi, hkr, -, hks⟩ := hke
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  have hlo : rspOf d - BitVec.ofNat 64 c.S = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  -- The call's stack is in the entry's.
  have hin : ∀ p, scratchRet d c.S p → scratchRet c.m0 (c.S + fsz) p := fun p hp ↦
    (stack_scratch h).mp (inRange_mono (by unfold scratchRet at hp; rwa [hlo] at hp) (by omega))
  have hsc : ∀ p, scratch d c.S p → scratchRet c.m0 (c.S + fsz) p := fun p hp ↦
    hin p (inRange_mono hp (by omega))
  have hst := staticsIn_eq hag
  -- A static byte: as at the entry, none of the runtime's, off the call's stack, data memory.
  have hstat : ∀ r ∈ staticsIn d.dmem, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
      ¬ scratch d c.S (r.1 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome :=
    fun r hr i hi ↦ by
      rw [hst] at hr
      obtain ⟨hm, hf, hs, -, -⟩ := static_byte h hr hi
      exact ⟨fun ho ↦ hf (hn.2.2.2 _ ho), fun hx ↦ hs (hsc _ hx), hk _ hm⟩
  refine ⟨⟨fun i hi ↦ hk _ (hmi i hi), ⟨fun i hi ↦ hk _ (hwi.1 i hi), ?_⟩, fun i hi ↦ hk _ (hms i hi),
    hnws⟩, hnwi, fun i hi hx ↦ hsi i hi (hin _ hx), fun r hr ↦ ?_, ?_, fun p hp ↦ by rw [hst]; exact hks p hp⟩
  · rw [← hwi.2]
    refine ProverX64V3Clmul.Shim.wordOf_congr fun i hi ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Repr.addr_add]
    exact hag _ idx_static _ (by omega)
  · obtain ⟨hm, hnw, hgot, hx⟩ := hkr r hr
    refine ⟨fun i hi ↦ hk _ (hm i hi), hnw, hgot, fun i hi ↦ ⟨(hx i hi).1, fun hs ↦ (hx i hi).2.1 (hin _ hs),
      fun ho ↦ ?_⟩⟩
    exact Ctx.not_fresh (hm i hi) (hx i hi).2.2 (hn.2.2.2 _ ho)
  · intro σs stk objs hS d' hd'
    refine StartStatics.congr hS fun r hr i hi ↦ hd' _ fun hx ↦ ?_
    obtain ⟨ho, hs, hm⟩ := hstat r hr i hi
    rcases hx with hx | hx | hx | hx
    · exact hks _ hx (by rw [← hst]; exact ⟨r, hr, inRange_ofs _ hi⟩)
    · exact ho hx
    · exact hs hx
    · rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm


/-! ## A call that writes the statics memory -/

/-- `callEff_rt` for a callee whose blocks `G` may be fresh or statics memory. -/
theorem callEff_rtSM (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st) {σ σ' : RtState} {W G : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    (hown : ∀ a, σ.own a → c.rc.Fresh a) (hk0 : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    {clim : List (Nat × Nat × Nat)} (hW : ∀ a, W a → InLim (A.envAt c.k g st.data) clim a ∨ G a)
    (hG : ∀ a, G a → c.rc.Fresh a ∨ c.SM a)
    (hborn : ∀ r b n, 6 ≤ r → (A.envAt c.k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Rc c σ G d1 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt c.k g st.data) c.Out c.m0 B g' p clim (Rc c σ G d1) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a ha ↦ by
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · refine .inr (.inl (.inr (.inl ?_)))
      unfold scratch at ha
      rwa [hrsp] at ha
    · rcases hW a ha with ha | ha
      · exact .inl ha
      · exact .inr (.inl (.inr (.inr (.inl ha))))
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  rc a ha := by
    have hf : ∀ a, c.rc.Fresh a → c.Out a ∨ Unm c.m0 a := fun a h ↦ h.imp .inl id
    rcases ha with ha | ha | ha | ha
    · exact hf a (hown a ha)
    · exact .inl (.inr (.inl ha))
    · rcases hG a ha with hg | hg
      · exact hf a hg
      · exact .inl (.inr (.inr hg))
    · refine .inr ?_
      unfold Unm
      cases h0 : c.m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
  apart r b n hr i hi := by
    by_cases h6 : r < 6
    · have hh := held_base h hrs hlab hA h6 hr hi
      rintro (ha | ha | ha | ha)
      · exact hh.not_fresh (hown _ ha)
      · exact hh.2.2.1 ha
      · rcases hG _ ha with hg | hg
        · exact hh.not_fresh hg
        · exact hh.2.2.2 hg
      · have := hk0 _ hh.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · exact hborn r b n (by omega) hr i hi
  kept := hpost.1.2
  saved := hpost.1.1

/-- **`call_step` for a callee that also writes the statics memory** (`G` fresh or `SM`). -/
theorem call_stepSM (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {l : Label}
    {i : Nat} (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i))
    {lim : List (Nat × Nat × Nat)}
    {todo : List HeapBlock} {σ : RtState} (hn : RtNow c.rc σ s1.data.dmem)
    (hk : Kept c.m0.dmem s1.data.dmem) (hrsp : rspOf s1.data = c.base)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hPc : Pc s1.data) (hi : B.i = i)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {G : BitVec 64 → Prop} (hG : ∀ a, G a → c.rc.Fresh a ∨ c.SM a)
    (hok : callOk2 σs res resM A B 6 S lim clim [] = true) (hB6 : B.rs.length ≤ 6)
    (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hQ : ∀ s2 : MachineState, Qc s1.data s2.data → ∃ (σ' : RtState) (W : BitVec 64 → Prop),
      RtPost c.rt c.S σ σ' W s1.data s2.data ∧
      (∀ a, W a → InLim (A.envAt c.k g s.data) clim a ∨ G a) ∧
      (∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone) ∧
      (∀ b ∈ todo, b ∈ σ'.live ∧ ∀ j < b.2, ¬ W (b.1 + BitVec.ofNat 64 j)) ∧
      (RtNow c.rc σ' s2.data.dmem → (TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
          TodoOk c.rc σ' todo s1.data.dmem s2.data.dmem) → Kept c.m0.dmem s2.data.dmem →
        P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2.data)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2) s1 := by
  refine At2.call hA hm hpc hspec hPc hi (Rc := Rc c σ G s1.data) hok fun s2 hq ↦ ?_
  obtain ⟨σ', W, hpost, hW, hown, hlive, hP'⟩ := hQ s2 hq
  have hk2 : Kept c.m0.dmem s2.data.dmem := hk.trans hpost.1.2
  have hn2 : RtNow c.rc σ' s2.data.dmem := rtNow_post hpost hn.2.2.2 hk fun a ha _ hns hsome ↦ by
    rcases hown a ha with h' | h'
    · exact absurd h' hns
    · rw [Option.isNone_iff_eq_none.mp h'] at hsome
      cases hsome
  have hce : CallEff (A.envAt c.k g s.data) c.Out c.m0 B
      (gC σs res resM (A.envAt c.k g s.data) s2.data) 6 clim (Rc c σ G s1.data) s1.data s2.data :=
    callEff_rtSM h hrs hlab hA hpost hn.2.2.2 hk hrsp hW hG fun r b n h6 hr j hj hrc ↦ by
      have hh := hheld r b n h6 hr j hj
      rcases hrc with h' | h' | h' | h'
      · exact hh.not_fresh (hn.2.2.2 _ h')
      · exact hh.2.2.1 h'
      · rcases hG _ h' with hg | hg
        · exact hh.not_fresh hg
        · exact hh.2.2.2 hg
      · have := hk _ hh.1
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none hB6,
    (fun q hq ↦ by rw [hBal] at hq; cases hq), (fun q hq ↦ by rw [hBbd] at hq; cases hq),
    (fun a ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcv (ha.elim id False.elim))),
    hP' hn2 (fun ht ↦ todo_post h hn ht (W := W) (hpost.2.2.2.1.mono fun a ha ↦ by
        rcases ha with ha | ha | ha | ha
        · exact .inl ha
        · refine .inr (.inl ?_)
          unfold scratch at ha
          rwa [hrsp] at ha
        · exact .inr (.inr (.inl ha))
        · exact .inr (.inr (.inr ha)))
      (fun b hb ↦ (hlive b hb).1) fun b hb j hj ↦ (hlive b hb).2 j hj) hk2⟩


/-! ## What a call keeps -/

/-- **A byte a call keeps**: data memory at the entry, none of the runtime's then, not the
callees' stack, not written (`W`). -/
theorem keep_post {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hrp : RtPost c.rt c.S σ σ' W d1 d2) (hn : RtNow c.rc σ d1.dmem) (hk : Kept c.m0.dmem d1.dmem)
    (hrsp : rspOf d1 = c.base) {a : BitVec 64} (hm0 : (c.m0.dmem.get? a).isSome)
    (hno : ¬ c.σ₀.own a) (hnb : ¬ c.Below a) (hW : ¬ W a) :
    d2.dmem.get? a = d1.dmem.get? a := by
  refine hrp.2.2.2.1 a fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact Ctx.not_fresh hm0 hno (hn.2.2.2 _ hx)
  · unfold scratch at hx
    rw [hrsp] at hx
    exact hnb hx
  · exact hW hx
  · have := hk _ hm0
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

/-- A frame byte is not the callees' stack. -/
theorem frame_not_below (h : SHyp c) {o : Nat} (ho : o < fsz + 8) :
    ¬ c.Below (c.base + BitVec.ofNat 64 o) := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  unfold SC.Below
  rw [inRange_iff (by omega), hl, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`PC63` across memory** that keeps the blocks, the input's bytes and the `Vec`'s pointer and
length words, `SBase` after, the ghosts below `120` kept. -/
theorem pc63_mem {g g' : Nat → BitVec 64} {d d' : MachineData} (hJ : PC63 c g d)
    (hb' : SBase c (nameOpBlocks g) d')
    (hblk : ∀ b ∈ nameOpBlocks g, ∀ i < b.2,
      d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i))
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d'.dmem.get? p = d.dmem.get? p)
    (hfr : ∀ o < 16, d'.dmem.get? (c.base + BitVec.ofNat 64 (slot 152 + o)) =
      d.dmem.get? (c.base + BitVec.ofNat 64 (slot 152 + o)))
    (he : ∀ k, k < 120 → g' k = g k) : PC63 c g' d' := by
  obtain ⟨prog, hmp, hmp', hlen, -, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hN1 : NamesVec c d'.dmem g c.A.names := by
    refine hN.frame (fun i hi ↦ ?_) hR
    have hn0 : (g 30).toNat ≠ 0 := by rw [hN.2.1]; omega
    have := hblk (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat)
      (by simp [nameOpBlocks, vecBlock, hn0]) i (by simp only; rw [hN.2.1]; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hov1 : OpsVec d'.dmem g prog := hov.frame fun h0 i hi ↦
    (hblk (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) (by simp [nameOpBlocks, vecBlock, h0]) i hi)
  have hpl1 : OpsPL c d'.dmem g := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · rw [hfr i (by omega)]
      exact (hpl i hi).1
    · rw [show slot 160 + i = slot 152 + (8 + i) by simp only [slot]; omega, hfr _ (by omega),
        show slot 152 + (8 + i) = slot 160 + i by simp only [slot]; omega]
      exact (hpl i hi).2
  exact ⟨prog, hmp, OpsJ.congr ⟨hmp', hlen, hb', hN1, hg, h33, hcap, hov1, hpl1⟩ he⟩

/-! ## `RandomState::new`'s keys -/

/-- **After `RandomState::new`'s keys** (`kR`): the `pc`s checked, the keys any two words. -/
abbrev PKR (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop := PE65 c g d

/-- **`e65`'s walk**: `RandomState::new`'s keys, its return at `kR`. -/
theorem stepE65 (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64} (hke : KeysEntry c tb)
    (hks : RandomStateSpec c.rt c.S c.SM tb) {Q : MachineState → Prop}
    (kK : ∀ g s, AtS c kR (PKR c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : e65.rs.take 6 = baseRs := rfl
  obtain ⟨hJ, lists, hle, hchk, h140⟩ := hA.p
  have hJ0 := hJ
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpl⟩ := hJ
  have hb0 : (e65.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (e65.envAt c.k g s.data) (withPL e65) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  refine walk_then hp wE65 hA.wf ⟨rfl, trivial⟩ hA.pc hm0 ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hw : writesWithin wE65.S0 dirty0 = true := by decide +kernel
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv⟩, hin1, hhole1, hag1⟩ := hb1
  have hrsp : rspOf s1.data = c.base := by
    have := leaf_ptr0 (A := e65) rfl hA.fixed hm (r := .rsp) (o := 0) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hkp := keysPre_at h hke hn hk1 hrsp hag1
  have hst := staticsIn_eq hag1
  refine (call_stepSM h hrs rfl hA (fun r b n h6 hr ↦ absurd (regions_lt hr) (by
      show ¬ r < 6; omega)) hm hpc (todo := nameOpBlocks g) hn hk1 hrsp (hks σ)
    ⟨hdf1, rtpre_of h hn hk1 hrsp, hkp⟩ rfl (σs := []) (res := [(.rax, 144), (.rdx, 145)])
    (resM := []) (lim := dirty0) (clim := []) (G := fun a ↦ c.SM a ∧ InRegions (keysRegions tb) a)
    (fun _ ha ↦ .inr ha.1) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    fun s2 hq ↦ ?_).bind fun s2 h2 ↦ kK _ s2 h2
  obtain ⟨hdf2, σ', hrp, hng, hlive, hhole, -⟩ := hq
  -- A byte of `KEYS` or `getrandom`'s statics is not fresh.
  have hkf : ∀ a, InRegions (keysRegions tb) a → ¬ c.rc.Fresh a := fun a ⟨r, hr, hin⟩ ↦ by
    obtain ⟨hmr, hnw, -, hx⟩ := hke.2.2.2.1 r hr
    obtain ⟨t, ht', rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
    exact Ctx.not_fresh (hmr t ht') (hx t ht').2.2
  refine ⟨σ', _, hrp, fun a ha ↦ .inr ha, hng, fun b hbm ↦ ⟨hlive ▸ (ht.2 b hbm).1,
    fun j hj hW ↦ hkf _ hW.2 ((ht.2 b hbm).2.1 j hj)⟩, fun hn2 htt hk2 ↦ ?_⟩
  have hkeep := fun {a} (hm0 : (c.m0.dmem.get? a).isSome) (hno : ¬ c.σ₀.own a) (hnb : ¬ c.Below a)
      (hW : ¬ (c.SM a ∧ InRegions (keysRegions tb) a)) ↦ keep_post hrp hn hk1 hrsp hm0 hno hnb hW
  have hR2 : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → s2.data.dmem.get? p = s1.data.dmem.get? p :=
    fun p hp hm0 ↦ hkeep hm0 (h.areas p hp).1
      (fun hB ↦ (h.areas p hp).2.1 ((stack_scratch h).mp (below_stack h hB)))
      fun hW ↦ (h.sm p hW.1).2.2.2.2.1 hp
  have hag2 : AgreeOn c.m0.dmem s2.data.dmem (staticsIn c.m0.dmem) := fun r hr i hi ↦ by
    obtain ⟨hm, hf, hs, -, -⟩ := static_byte h hr hi
    rw [hkeep hm (fun ho ↦ hf (.inl ho)) (fun hB ↦ hs ((stack_scratch h).mp (below_stack h hB)))
      fun hW ↦ hkp.2.2.2.2.2 _ hW.2 (by rw [hst]; exact ⟨r, hr, inRange_ofs _ hi⟩)]
    exact hag1 r hr i hi
  have htt' := htt (TodoOk.self ht)
  have hb2 : SBase c (nameOpBlocks g) s2.data :=
    ⟨hdf2, ⟨σ', hn2, TodoOk.self htt', by rw [LiveFrom, hlive]; exact hlv⟩,
      fun p hp hm0 ↦ (hR2 p hp hm0).trans (hin1 p hp hm0), hhole1.trans hhole, hag2⟩
  have hgk : ∀ k, k < 144 → gC [] [(.rax, 144), (.rdx, 145)] [] (e65.envAt c.k g s.data) s2.data k = g k :=
    fun k hk ↦ by rw [gCsv (by simp; omega) rfl]; rfl
  have hfw : ∀ o < 16, findWrite 0 (slot 152 + o) wE65.S0.mem = none := by decide +kernel
  refine ⟨pc63_mem hJ0 hb2
      (fun b hbm i hi ↦ ((htt'.2 b hbm).2.2.1 i hi).trans
        (todo_same h hrs hA hb (by decide +kernel) hsame hbm hi))
      (fun p hp hm0 ↦ (hR2 p hp hm0).trans (hin1 p hp hm0 |>.trans (hb.2.2.1 p hp hm0).symm))
      (fun o ho ↦ by
        rw [hkeep (held_frame h (by simp only [slot, fsz]; omega)).1
          (held_frame h (by simp only [slot, fsz]; omega)).2.1
          (frame_not_below h (by simp only [slot, fsz]; omega))
          fun hW ↦ (h.sm _ hW.1).2.1 (frame_scratch h (inRange_ofs _ (by simp only [slot, fsz]; omega)))]
        exact leaf_frame rfl hA hm (by simp only [slot, fsz]; omega) (hfw o ho))
      fun k hk ↦ hgk k (by omega), lists, hle, hchk, by rw [hgk 140 (by omega)]; exact h140⟩

end

end


end ProverX64V3Clmul.Shim.Start

