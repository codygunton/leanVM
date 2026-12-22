module

public import ProverAsm.Witness.X64.Glue.Announce.Pushes
public meta import ProverAsm.Witness.X64.Glue.Announce.Walks

/-!
# The chain's calls of `duplex`

- `Ok.duplex_frame`: at a call of `duplex` with RSP the frame's base, the state `240` bytes at frame offset `o` and
  the challenge `24` at `u`: the callee's stack, the round constants, both mapped, all apart (`DuplexPre`'s
  conditions but the state);
- `Ok.duplex_eff`: what `duplex` does, as `At2.call` asks for it;
- `gC_stRes`: the ghosts after a call that leaves a state at frame offset `o`, its words from `a`.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Transcript.X64Tier (Apart.sub Apart.symm disjoint4_iff inRange_add)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The ghosts a call's memory results `stRes o a` give: the words from `a`. -/
theorem stRes_find (o : Nat) : ∀ i < 30, (stRes o 64).find? (fun q ↦ q.2.2 == 64 + i) = some (0, o + 8 + 8 * i, 64 + i) := by
  intro i hi
  interval_cases i <;> rfl

theorem stRes_find94 (o : Nat) : ∀ i < 30, (stRes o 94).find? (fun q ↦ q.2.2 == 94 + i) = some (0, o + 8 + 8 * i, 94 + i) := by
  intro i hi
  interval_cases i <;> rfl

theorem exOf_stRes (o a j : Nat) (hj : j < a ∨ a + 30 ≤ j) : (exOf [] (stRes o a)).contains j = false := by
  simp only [exOf, stRes, List.map_nil, List.nil_append, List.map_map, List.contains_eq_mem, decide_eq_false_iff_not,
    List.mem_map, List.mem_range, Function.comp, not_exists, not_and]
  omega

section
variable [Kraken.Labels]

theorem gC_stRes_out {o a : Nat} {env : Env} {d : MachineData} {j : Nat} (hj : j < a ∨ a + 30 ≤ j) :
    gC [] [] (stRes o a) env d j = env.vars j :=
  gC_gok [] [] (stRes o a) env d j (exOf_stRes o a j hj)

theorem gC_stRes_in {o : Nat} {env : Env} {d : MachineData} {i : Nat} (hi : i < 30) :
    gC [] [] (stRes o 64) env d (64 + i) = word d.dmem (env.base 0 + BitVec.ofNat 64 (o + 8 + 8 * i)) := by
  unfold gC
  rw [show ([] : List (Reg64 × Nat)).find? (fun q ↦ q.2 == 64 + i) = none from rfl]
  simp only
  rw [stRes_find o i hi]

theorem gC_stRes_in94 {o : Nat} {env : Env} {d : MachineData} {i : Nat} (hi : i < 30) :
    gC [] [] (stRes o 94) env d (94 + i) = word d.dmem (env.base 0 + BitVec.ofNat 64 (o + 8 + 8 * i)) := by
  unfold gC
  rw [show ([] : List (Reg64 × Nat)).find? (fun q ↦ q.2 == 94 + i) = none from rfl]
  simp only
  rw [stRes_find94 o i hi]

end

section
variable [Host] {k : Nat} {x : Ctx}

theorem frameAt_toNat (hx : Ok x) {o : Nat} (ho : o ≤ 2888) : (frameAt x.m0 o).toNat = x.r0.toNat + o := by
  have := hx.r0
  unfold frameAt ProverAsm.Statement.Commit.off
  exact toNat_add_ofNat _ _ (by simp only [Ctx.r0] at *; omega)

/-- **A call of `duplex`'s frame**: the callee's stack, the round constants, the state and the challenge, mapped
and apart. -/
theorem Ok.duplex_frame (hx : Ok x) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ)
    (hd : ∀ q ∈ A.dirty, (q.1 = 0 ∨ q.1 ∈ A.born) ∧ q.2.2 ≤ sizeAt A.toCut q.1)
    (hlim : ∀ q ∈ limW, ((q.1 = 0 ∨ q.1 ∈ A.born) ∧ q.2.2 ≤ sizeAt A.toCut q.1) ∨ A.rs.length ≤ q.1)
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S limW = true)
    (hrsp : rspOf d = fragBase x.m0) {σc : RtState} {hv : VecHdr} (hr : RtB x σc hv d)
    {o u : Nat} (ho : o + 240 ≤ 2888) (hu : u + 24 ≤ 2888) (hap : o + 240 ≤ u ∨ u + 24 ≤ o) :
    StackOk d duplexStack ∧ RcAt d.dmem ∧ Mapped d.dmem (frameAt x.m0 o) 240 ∧
      Mapped d.dmem (frameAt x.m0 u) 24 ∧
      Disjoint [stackRegion d duplexStack, (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (frameAt x.m0 o, 240), (frameAt x.m0 u, 24)] := by
  have hk : Kept x.m0.dmem d.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrs0 : A.rs[0]? = some (17, 2888 + 8) := by rcases hrs with h | h <;> rw [h] <;> rfl
  have h0 := hx.r0
  have hsd := hx.sd
  have hS8 := hx.S8
  have hds : duplexStack = 296 := rfl
  rw [hds] at hsd
  have hfb : (fragBase x.m0).toNat = x.r0.toNat - 8 := fragBase_toNat (by have := h0.1; simp only [Ctx.r0] at this; omega)
  have hst : (rspOf d - BitVec.ofNat 64 duplexStack).toNat = x.r0.toNat - 8 - duplexStack := by
    rw [sub_toNat (by rw [hrsp, hfb, hds]; simp only [Ctx.r0] at *; omega), hrsp, hfb]
  have hfm : ∀ o', o' ≤ 2880 → ∀ n, o' + n ≤ 2888 → Mapped d.dmem (frameAt x.m0 o') n := fun o' _ n hn i hi ↦ by
    have := hx.ff.mapped hx.stk hx.S8 (o' + 8 + i) (by omega)
    rw [← addr_add, fragBase_add _ (by omega), show o' + 8 - 8 = o' by omega] at this
    rw [show frameAt x.m0 o' = rspOf x.m0 + BitVec.ofNat 64 o' from rfl]
    exact hk _ this
  have hstk := (callee_rtPre hx.rtPre hx.sd hrsp hk hr.1.1 hr.1.2.1 hr.1.2.2 hr.2.2.2.1).1
  have hrc : RcAt d.dmem := fun i hi ↦ by
    have hl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
      simp only [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap, NativeRustc.length_wordBytes, List.map_const',
        List.sum_replicate, smul_eq_mul]
      rfl
    have hi' : i < rcSize := by rw [hl] at hi; exact hi
    rw [far_keep hx hA hrs0 hd hm hw hlim (hx.read_far hx.rc_mem hi')]
    exact hx.rcAt i hi
  have hrca := hx.rc_apart
  have hrcnw : NoWrap ProverAsm.Statement.TranscriptTier.rcAddr rcSize :=
    hx.disj.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx.rc_mem))
  have hbig := hx.big_toNat
  refine ⟨hstk, hrc, hfm o (by omega) 240 ho, hfm u (by omega) 24 hu, ?_⟩
  rw [disjoint4_iff]
  unfold stackRegion
  have hfo := frameAt_toNat hx (o := o) (by omega)
  have hfu := frameAt_toNat hx (o := u) (by omega)
  refine ⟨⟨?_, hrcnw, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NoWrap; rw [hst, hds]; simp only [Ctx.r0] at *; omega
  · unfold NoWrap; rw [hfo]; simp only [Ctx.r0] at *; omega
  · unfold NoWrap; rw [hfu]; simp only [Ctx.r0] at *; omega
  · exact ProverAsm.Transcript.X64Tier.Apart.sub (n' := duplexStack + 8) hrca (by rw [hst, hbig, hds]; simp only [Ctx.r0] at *; omega) (by rw [hst, hbig, hds]; simp only [Ctx.r0] at *; omega)
  · unfold Apart; rw [hst, hfo, hds]; simp only [Ctx.r0] at *; omega
  · unfold Apart; rw [hst, hfu, hds]; simp only [Ctx.r0] at *; omega
  · have h1 := ProverAsm.Transcript.X64Tier.Apart.sub (a' := frameAt x.m0 o) (n' := 240) hrca
      (by rw [hfo, hbig]; simp only [Ctx.r0] at *; omega) (by rw [hfo, hbig]; simp only [Ctx.r0] at *; omega)
    exact ProverAsm.Transcript.X64Tier.Apart.symm h1
  · have h1 := ProverAsm.Transcript.X64Tier.Apart.sub (a' := frameAt x.m0 u) (n' := 24) hrca
      (by rw [hfu, hbig]; simp only [Ctx.r0] at *; omega) (by rw [hfu, hbig]; simp only [Ctx.r0] at *; omega)
    exact ProverAsm.Transcript.X64Tier.Apart.symm h1
  · unfold Apart; rw [hfo, hfu]; omega


/-- **What `duplex` does**, called with RSP the frame's base, the state at frame offset `o` and the challenge at `u`
in the call's ranges `clim`: memory changed there and on its stack, as `At2.call` asks for it. -/
theorem Ok.duplex_eff (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) (hB : Base x g)
    (hslot : A.rs = rsJ → ∀ i < 24, Old x (g 20 + BitVec.ofNat 64 i))
    {d1 d2 : MachineData} (hrsp : rspOf d1 = fragBase x.m0) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    {clim : List (Nat × Nat × Nat)} {o u : Nat}
    (hfs : ∀ a, InRange (frameAt x.m0 o) 240 a → InLim (A.envAt k g st.data) clim a)
    (hout : ∀ a, InRange (frameAt x.m0 u) 24 a → InLim (A.envAt k g st.data) clim a)
    (hso : SameOutside d1.dmem d2.dmem
      (fun a ↦ InRange (frameAt x.m0 o) 240 a ∨ InRange (frameAt x.m0 u) 24 a ∨ scratch d1 duplexStack a))
    (hsv : Saved d1 d2) :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p clim (scratch d1 duplexStack) d1 d2 := by
  have hsd := hx.sd
  refine ⟨hso.mono fun a h ↦ ?_, fun a h ↦ .inl (hx.callee_out hsd hrsp h), fun r b n hb i hi hs ↦ ?_, hsv.2, hsv.1⟩
  · rcases h with h | h | h
    · exact .inl (hfs a h)
    · exact .inl (hout a h)
    · exact .inr (.inl h)
  · have hb' : (A.regions g)[r]? = some (b, n) := hb
    have hn := hx.callee_near' hsd hrsp hs
    by_cases hr3 : r < 3
    · rcases hx.region_mine hA hrs hB hb' hr3 hi with h | h
      · have := (callee_scratch hx.stk hsd hrsp hs).2
        rw [hx.ff.inFrag_iff] at h
        omega
      · exact far_not_near h hn
    · obtain ⟨-, hJ, rfl, rfl⟩ := ((regions_cases hrs hb').resolve_left (by omega)).resolve_left (by omega)
        |>.resolve_left (by omega)
      exact hx.near_not_old hn (hslot hJ i hi)

end

end

end ProverAsm.Witness.X64.Glue.Announce
