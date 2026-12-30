module

public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Kit

/-!
# `g_pow`: memory and the runtime along the function

From `GPowPre`: the runtime at the entry (`rtIn_init`) and along writes to the call's stack
(`rtIn_frame`, `Rt.frame`), a leaf's writes to the frame (`frame_leaf`), the bytes the function
only reads as at the entry (`consts_kept`), the callees' preconditions (`callPre_of` for `TABLES`'
initializer, `clmulPre_of`), the tables' buffers as new regions (`buf_fresh`, `fresh_bufs`) and the
return (`post_of`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.GPow

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Enc (Built CallPre apart_of_bytes wordAt_congr)
open ProverAsm.Bus.X64.LayoutTables (ClmulPre)
open ProverAsm.Statement.Bus (clmulRodata)

set_option Elab.async false

@[expose] public section

theorem not_unm_of {m0 : MachineData} {a : BitVec 64} (h : (m0.dmem.get? a).isSome) : ¬Unm m0 a :=
  fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at h
    cases h

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {e : Nat} {m0 : MachineData}

theorem pre_rt (hpre : GPowPre rt S σ0 e m0) : RtPre rt S σ0 m0 := hpre.1

theorem pre_tables (hpre : GPowPre rt S σ0 e m0) : TablesOk σ0 m0 S [] := hpre.2.2.2.2.2.1

theorem pre_consts (hpre : GPowPre rt S σ0 e m0) : ConstsOk σ0 m0 S [tablesRegion] :=
  hpre.2.2.2.2.2.2

theorem pre_sol (hpre : GPowPre rt S σ0 e m0) :
    StackOffLive σ0 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hpre.2.2.2.1

/-- `TABLES` is off the call's stack. -/
theorem tables_off (hpre : GPowPre rt S σ0 e m0) {i : Nat} (hi : i < 56) :
    ¬scratchRet m0 S (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts (pre_rt hpre)
  exact ProverX64V3Clmul.Shim.ProgramNew.not_scratch_of_offStack hS0 hS1 (pre_tables hpre).2.1 hi

/-- **The runtime at the entry.** -/
theorem rtIn_init (hpre : GPowPre rt S σ0 e m0) : RtIn False rt σ0 m0 [] m0 := by
  have hrt := pre_rt hpre
  exact ⟨hpre.2.1, σ0, ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1, rfl, rfl⟩, fun a ha => .inl ha⟩, (pre_tables hpre).1,
    fun b hb => hb, fun b hb hb0 => absurd hb hb0,
    ⟨List.nodup_nil, fun b hb => absurd hb List.not_mem_nil⟩, fun b hb hb0 => absurd hb hb0,
    fun b hb => absurd hb List.not_mem_nil, ⟨False.elim, fun b hb => .inl hb, .inl fun _ _ => rfl⟩, HoleKept.refl m0⟩

/-- **The runtime across writes to the call's stack.** -/
theorem rtIn_frame (hpre : GPowPre rt S σ0 e m0) {d d' : MachineData} (h : RtIn False rt σ0 m0 [] d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hR : ∀ a, R a → scratchRet m0 S a) : RtIn False rt σ0 m0 [] d' := by
  have hrt := pre_rt hpre
  obtain ⟨-, σ, -, htab, -, -, -, hnf, -, -⟩ := id h
  refine RtIn.frame h hs hk hdf (fun a ha => .inl ⟨(stack_ok hrt (hR a ha)).2,
      not_unm_of (stack_ok hrt (hR a ha)).1⟩)
    (fun l hl i hi hr => hrt.2.2.2.2.2 l hl i hi (hR _ hr))
    (fun i hi hr => tables_off hpre hi (hR _ hr))
    (fun b hb i hi hr => live_off_stack hrt (pre_sol hpre) hnf (gPowBlocks_live htab hb) hi (hR _ hr))

/-- **`Rt` across writes to the call's stack.** -/
theorem Rt.frame (hpre : GPowPre rt S σ0 e m0) {d d' : MachineData} (h : Rt rt σ0 m0 d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hR : ∀ a, R a → scratchRet m0 S a) : Rt rt σ0 m0 d' := by
  have ht : ∀ i < 56, d'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi =>
    hs _ fun hr => tables_off hpre hi (hR _ hr)
  exact ⟨rtIn_frame hpre h.1 hs hk hdf hR, tables_wordAt (o := 48) ht (by omega) h.2.1,
    fun hb i hi => (ht i hi).trans (h.2.2 hb i hi)⟩

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- The frame's base. -/
theorem base17 [Host] (hA : AtG k σ0 S m0 c P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]
  exact (BitVec.add_sub_cancel _ _).symm

/-- The frame, region `0`. -/
theorem region0 (hA : AtG k σ0 S m0 c P g st) (h0 : c.rs[0]? = some (17, fsz + 8)) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h0, Option.map_some, base17 hA]

/-- `TABLES`, region `1`. -/
theorem region1 (hA : AtG k σ0 S m0 c P g st) (h1 : c.rs[1]? = some (18, 56))
    (hl : c.labels.lookup gPowTablesLabel = some 1) :
    (c.envAt k g st.data).regions[1]? = some (addrOf gPowTablesLabel, 56) := by
  have hb : (c.envAt k g st.data).regions[1]? = some (g 18, 56) := by
    show (c.regions g)[1]? = _
    rw [Cut.regions_get, h1]
    rfl
  have h18 : g 18 = addrOf gPowTablesLabel := by
    rw [← Env.base_eq hb]
    exact hA.m.labels _ _ hl
  rw [hb, h18]

/-- **A leaf writing the frame only**: memory changed only in the frame, data memory kept, the
direction flag kept. -/
theorem frame_leaf (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) (hA : AtG k σ0 S m0 c P g st)
    (h0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d) (hw : writesWithin Sy [(0, 0, fsz)] = true) :
    SameOutside st.data.dmem d.dmem (FrameB m0) ∧ Kept st.data.dmem d.dmem ∧ d.df = st.data.df := by
  obtain ⟨hS0, hS1⟩ := stack_facts (pre_rt hpre)
  have hb0 := region0 hA h0 (d := st.data)
  refine ⟨(hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_,
    hm.kept_ro hA.wf, hm.df⟩
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [toNat_sub_ofNat (by omega)] at h1 h2
  exact ⟨by omega, by omega⟩

/-- **A dirty byte** of a cut past the push is on the frame or in `TABLES`. -/
theorem dirty_cases (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) (hA : AtG k σ0 S m0 c P g st)
    (h0 : c.rs[0]? = some (17, fsz + 8)) (h1 : c.rs[1]? = some (18, 56))
    (hl : c.labels.lookup gPowTablesLabel = some 1) (hd : c.dirty = [(0, 0, fsz), (1, 0, 56)])
    {a : BitVec 64} (h : InLim (c.envAt k g st.data) c.dirty a) :
    scratch m0 S a ∨ InRange (addrOf gPowTablesLabel) 56 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts (pre_rt hpre)
  have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := (pre_tables hpre).1.2.2.1
  obtain ⟨q, hq, b, sz, hb, h1', h2'⟩ := h
  rw [hd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1' h2'
    rw [toNat_sub_ofNat (by omega)] at h1' h2'
    exact .inl (frame_scratch (pre_rt hpre) hS (by omega) (by omega))
  · rw [region1 hA h1 hl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1' h2'
    unfold NoWrap at hnwT
    exact .inr ((inRange_iff hnwT).mpr ⟨by omega, by omega⟩)

/-- **The callees' constants are as at the entry** at a cut past the push. -/
theorem consts_kept (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) (hA : AtG k σ0 S m0 c P g st)
    (h0 : c.rs[0]? = some (17, fsz + 8)) (h1 : c.rs[1]? = some (18, 56))
    (hl : c.labels.lookup gPowTablesLabel = some 1) (hd : c.dirty = [(0, 0, fsz), (1, 0, 56)])
    {ts : List (Label × List UInt8)} (hts : ts ∈ [clmulRodata, ProverAsm.Statement.Keccak.keccakFTables])
    {t : Label × List UInt8} (ht : t ∈ ts) {i : Nat} (hi : i < t.2.length) :
    st.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hta, hap, hown⟩ := pre_consts hpre ts hts
  obtain ⟨-, hmap, hnw, hst⟩ := hta t ht
  have hns : ¬scratchRet m0 S ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    ProverX64V3Clmul.Shim.ProgramNew.not_scratch_of_offStack hS0 hS1 ⟨hnw, hst⟩ hi
  have hno := hown t ht i hi
  have hnu := not_unm_of (m0 := m0) (hmap i hi)
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hpre hS hA h0 h1 hl hd h with h | h
    · refine hns ?_
      unfold scratch at h
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
    · refine hap _ ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩ ⟨_, List.mem_cons_self .., h⟩
      unfold NoWrap at hnw
      exact (inRange_iff hnw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  · exact h.elim hno hnu
  · rcases out_cases hrt h with h | h
    · exact hno h
    · refine hns ?_
      unfold scratch at h
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
  · exact hnu h

omit [Host] in
/-- A range apart from the caller's stack is apart from a callee's, entered `fsz` below. -/
theorem apart_call {Sc : Nat} (hS : Sc + fsz ≤ S) {d : MachineData} (hS0 : S ≤ (rspOf m0).toNat)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {x : BitVec 64} {n : Nat}
    (h : Apart x n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart x n (rspOf d - BitVec.ofNat 64 Sc) (Sc + 8) := by
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold Apart at h ⊢
  rw [toNat_sub_ofNat hS0] at h
  rw [toNat_sub_ofNat (by omega), h1]
  omega

/-- A callee's stack, entered `fsz` below, is the caller's. -/
theorem scratch_call {Sc : Nat} (hrt : RtPre rt S σ0 m0) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (h : scratchRet d Sc p) :
    scratchRet m0 S p := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratchRet at h ⊢
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack, entered `fsz` below, is outer memory. -/
theorem scratch_out {Sc : Nat} (hrt : RtPre rt S σ0 m0) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (h : scratch d Sc a) :
    Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratch at h
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), h1] at h
  refine .inr ?_
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A byte of a callee's scratch stack, entered `fsz` below: on the caller's stack, below the
frame. -/
theorem callee_scratch {Sc : Nat} (hrt : RtPre rt S σ0 m0) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (h : scratch d Sc a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - fsz := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratch at h
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), h1] at h
  refine ⟨?_, by omega⟩
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **The callee's stack**: its `Sc` bytes and return address, from the caller's. -/
theorem stackOk_call {Sc : Nat} (hrt : RtPre rt S σ0 m0) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) : StackOk d Sc := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  have hs : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sc + i)) := by
    unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega),
      toNat_sub_ofNat hS0]
    omega
  have := hk.getRt (hrt.2.2.2.1 _ hs) (hrt.1.2.2 (S - fsz - Sc + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sc + i) =
      rspOf d - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), h1]; omega), toNat_sub_ofNat (by omega), h1]
    omega
  rwa [he] at this

/-- **`TABLES`' initializer's precondition** at the call: the caller's memory changed only in the
frame, the callee entered `fsz` below. -/
theorem callPre_of {Sc : Nat} (hpre : GPowPre rt S σ0 e m0) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hs : SameOutside m0.dmem d.dmem (FrameB m0))
    (hk : Kept m0.dmem d.dmem) (hdf : d.df = false) : CallPre rt Sc σ0 d := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hS' : fsz ≤ S := by omega
  have hoff : ∀ {a}, ¬scratchRet m0 S a → d.dmem.get? a = m0.dmem.get? a := fun h =>
    hs _ fun hf => h (frame_stack hrt hS' hf)
  have hrtat : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ0 d :=
    ProverAsm.Bus.X64.RtAt.frame (R := FrameB m0) ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1, rfl, rfl⟩, fun a ha => .inl ha⟩ hs hk
      (fun a ha => (frame_ok hrt hS' ha).2.1)
      (fun l hl i hi hf => hrt.2.2.2.2.2 l hl i hi (frame_stack hrt hS' hf))
  obtain ⟨htab, hTo, hTg, hTr, hTl, hvt, hvo, hvn, hva, hvr, herr, hero, hert, hern⟩ := pre_tables hpre
  have h16 : (rspOf d).toNat % 16 = 8 := by
    have h8 := hpre.2.2.1
    have hf : fsz = 16 := rfl
    rw [hrsp, toNat_sub_ofNat (by omega)]
    omega
  refine ⟨⟨stackOk_call hrt hS hrsp hk.toRel, hrtat.1, hrtat.2.1.1,
      fun p hp => hrt.2.2.2.1 p (scratch_call hrt hS hrsp hp), hrtat.got,
      fun l hl i hi hsr => hrt.2.2.2.2.2 l hl i hi (scratch_call hrt hS hrsp hsr)⟩,
    hdf, h16, fun b hb => apart_call hS hS0 hrsp (pre_sol hpre b hb),
    ⟨gPowTablesAt_frame htab (fun i hi => hoff (tables_off hpre hi))
        (fun b hb i hi => hoff (live_off_stack hrt (pre_sol hpre) (fun b hb hb0 => absurd hb hb0)
          (gPowBlocks_live htab hb) hi)),
      ⟨hTo.1, apart_call hS hS0 hrsp hTo.2⟩, hTg, hTr, hTl,
      ⟨wordAt_congr hvt.1 fun i hi =>
          hoff (ProverX64V3Clmul.Shim.ProgramNew.not_scratch_of_offStack hS0 hS1 hvo hi), hvt.2⟩,
      ⟨hvo.1, apart_call hS hS0 hrsp hvo.2⟩, hvn, hva, hvr,
      ⟨fun i hi => by rw [hoff (herr.2.2 i hi)]; exact herr.1 i hi, herr.2.1,
        fun i hi h => herr.2.2 i hi (scratch_call hrt hS hrsp h)⟩, hero, hert, hern⟩,
    fun ts hts => ?_⟩
  obtain ⟨hta, hap, hown⟩ := pre_consts hpre ts hts
  refine ⟨ProverAsm.Bus.X64.LayoutTables.tablesAt_below hta hS0 hS hrsp fun t ht i hi => hoff ?_, hap,
    hown⟩
  obtain ⟨-, -, hnw, hst⟩ := hta t ht
  exact ProverX64V3Clmul.Shim.ProgramNew.not_scratch_of_offStack hS0 hS1 ⟨hnw, hst⟩ hi

/-- **`clmul`'s precondition** at a call from a cut past the push: the callee entered `fsz` below,
its constants as at the entry. -/
theorem clmulPre_of {Sc : Nat} (hpre : GPowPre rt S σ0 e m0) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (htab : ∀ t ∈ clmulRodata, ∀ i < t.2.length,
      d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)) : ClmulPre Sc d := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  exact ⟨stackOk_call hrt hS hrsp hk,
    ProverAsm.Bus.X64.LayoutTables.tablesAt_below ((pre_consts hpre) _ (List.mem_cons_self ..)).1 hS0 hS
      hrsp htab⟩

/-- **The return**: `GPowPost` from `Rt`, the callee-saved registers and data memory kept, memory
changed only on the call's stack, in `TABLES`, the runtime's memory and what was not data memory,
RAX `g^e`'s word. -/
theorem post_of {d : MachineData} (h : Rt rt σ0 m0 d)
    (hsv : SavedRel (rtRel σ0.own) m0 d)
    (hso : SameOutside m0.dmem d.dmem
      (fun a => scratch m0 S a ∨ InRange (addrOf gPowTablesLabel) 56 a ∨ σ0.own a ∨ Unm m0 a))
    (hrax : (reg d .rax).toNat = ProverAsm.Model.Shim.gPowWord e) : GPowPost rt S σ0 e m0 d := by
  obtain ⟨⟨hdf, σ', hrtat, htab, hkl, hnl, -, hnf, -, htf, hhk⟩, hb, hsame⟩ := h
  refine ⟨σ', hdf, ⟨⟨rtPost_saved hsv fun _ h => h, hrtat.1, hrtat.2.1.1, hso.mono fun a h => ?_,
      fun p hp => (hrtat.2.2 p hp).elim .inl fun h => .inr (.inl h), hrtat.2.1.2⟩,
    fun p hp => hrtat.2.2 p hp⟩, hkl, hnl, htf.2.1, hnf, htab, hb, hsame, hrax, hhk⟩
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inl h
  · exact .inr (.inr (.inr h))

omit [Host] in
/-- A call leaf's writes lie in its ranges. -/
theorem callOk2_writes {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {Sy : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p Sy lim clim cp = true) : writesWithin Sy lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-! ## The tables' buffers as regions -/

/-- With `TABLES` not built at the entry, it has no buffer then. -/
theorem gPowBlocks_nil (hpre : GPowPre rt S σ0 e m0) (h : ¬Built m0) : gPowBlocks m0.dmem = [] := by
  have hmap := (pre_tables hpre).1.2.1
  have hw : wordOf m0.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0 := fun hw =>
    h ⟨fun i hi => by
        rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i =
          addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) from ProverAsm.Model.End.Repr.addr_add _ _ _]
        exact hmap (48 + i) (by omega), hw⟩
  simp only [gPowBlocks, hw, ↓reduceIte]

/-- **A buffer of `TABLES`** at a state past the initializer: data memory, not wrapping around,
apart from the frame; not outer memory if `TABLES` was built at the entry, otherwise handed out
since (outer memory or not data memory at the entry). -/
theorem buf_fresh (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) {d : MachineData} (h : Rt rt σ0 m0 d)
    {t : HeapBlock} (ht : t ∈ gPowBlocks d.dmem) (hsz : 2 ^ 19 ≤ t.2) :
    Mapped d.dmem t.1 (2 ^ 19) ∧ NoWrap t.1 (2 ^ 19) ∧
      Apart t.1 (2 ^ 19) (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) ∧
      (Built m0 → ∀ i < 2 ^ 19, ¬Out σ0 S m0 (t.1 + BitVec.ofNat 64 i)) ∧
      (¬Built m0 → ∀ i < 2 ^ 19,
        Out σ0 S m0 (t.1 + BitVec.ofNat 64 i) ∨ m0.dmem.get? (t.1 + BitVec.ofNat 64 i) = none) := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨⟨-, σ, hrtat, htab, -, -, -, hnf, -, htf, -⟩, -, hsame⟩ := h
  have hlive : t ∈ σ.live := gPowBlocks_live htab ht
  obtain ⟨hmap, hnw, -, -, -, -⟩ := hrtat.2.1.1.2.2 t hlive
  unfold NoWrap at hnw
  have hoff : ∀ i < 2 ^ 19, ¬scratchRet m0 S (t.1 + BitVec.ofNat 64 i) := fun i hi =>
    live_off_stack hrt (pre_sol hpre) hnf hlive (by omega)
  have hnout : ∀ i < 2 ^ 19, ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) (t.1 + BitVec.ofNat 64 i) :=
    fun i hi hin => hoff i hi (by
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at hin ⊢
      omega)
  refine ⟨fun i hi => hmap i (by omega), by unfold NoWrap; omega, ?_, fun hb i hi => ?_,
    fun hb i hi => ?_⟩
  · refine apart_of_bytes (by unfold NoWrap; rw [toNat_sub_ofNat (by omega)]; omega) (by decide)
      (by decide) fun i hi hin => hoff i hi (frame_stack hrt hS ?_)
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hin
    exact ⟨by omega, by omega⟩
  · have hgb : gPowBlocks d.dmem = gPowBlocks m0.dmem := gPowBlocks_frame (hsame hb)
    have h0 : t ∈ σ0.live := gPowBlocks_live (pre_tables hpre).1 (hgb ▸ ht)
    exact fun ho => ho.elim (hrt.2.2.1.1 t h0 i (by omega)) (hnout i hi)
  · have h0 : t ∉ σ0.live := by
      rcases htf.2.1 t ht with h | h
      · rw [gPowBlocks_nil hpre hb] at h
        cases h
      · exact h
    rcases hnf t hlive h0 i (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **The tables' buffers as new regions** from `2` on, read-only, region `0` the frame and the
only one not read-only below `2`; born unless `TABLES` was built at the entry (`b`). -/
theorem fresh_bufs (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) {d : MachineData} (h : Rt rt σ0 m0 d)
    {b : Bool} (hb : b = true ↔ Built m0) {B : Cut2} {g' : Nat → BitVec 64}
    (hro : ∀ r, 2 ≤ r → r < B.rs.length → r ∈ B.ro) (h01 : ∀ r, r < 2 → r ∉ B.ro → r = 0)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8))
    (hborn : ∀ r, 2 ≤ r → r < B.rs.length → (r ∈ B.born ↔ b = false))
    (hbuf : ∀ r, 2 ≤ r → ∀ x n, (B.regions g')[r]? = some (x, n) →
      n = 2 ^ 19 ∧ ∃ t ∈ gPowBlocks d.dmem, t.1 = x ∧ 2 ^ 19 ≤ t.2) :
    Fresh2 m0 d (Out σ0 S m0) B g' 2 := by
  intro r hr x n hx
  obtain ⟨rfl, t, ht, rfl, hsz⟩ := hbuf r hr x n hx
  obtain ⟨hmap, hnw, hap, hnb, hbn⟩ := buf_fresh hpre hS h ht hsz
  have hrro : r ∈ B.ro := hro r hr (regions_lt hx)
  refine ⟨hmap, hnw, fun r2 x2 n2 hne hx2 hro2 => ?_, fun hn => ?_, fun hn => ?_⟩
  · have hr2 : r2 ∉ B.ro := hro2.resolve_left fun h => h hrro
    have hlt : r2 < 2 := by
      by_contra hc
      exact hr2 (hro r2 (by omega) (regions_lt hx2))
    obtain rfl := h01 r2 hlt hr2
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hx2
    obtain ⟨rfl, rfl⟩ := hx2
    exact hap
  · have : b = true := by
      cases hbv : b
      · exact absurd ((hborn r hr (regions_lt hx)).mpr hbv) hn
      · rfl
    exact hnb (hb.mp this)
  · have hf := (hborn r hr (regions_lt hx)).mp hn
    exact hbn fun hB => by rw [← hb] at hB; rw [hf] at hB; cases hB

end

end

end ProverX64V3Clmul.Shim.ProgramNew.GPow
