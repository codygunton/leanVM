module

public import ProverAsm.Witness.X64.Glue.Announce.Rt
public import ProverAsm.Witness.X64.Glue.Announce.Walks

/-!
# What the announce chain's steps share

- `regions_cases`: a cut's regions, the frame (0), the public input (1), the IV (2) and at a push the slot (3);
- `Mine`: the bytes of the frame, the public input and the IV, neither `Old` nor outer memory and data memory at
  the entry (`Ok.region_mine`);
- `Ok.leaf_rt`: the runtime at a walk's leaf, the walk's writes in the frame and the slot;
- `Ok.vecAt_leaf`: the proof's `Vec` header at a leaf from its words (`VecLeaf`);
- `Ok.callEff`: what a callee entered at the frame's base does, as `At2.call` asks for it.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Transcript.X64Tier (inRange_add InRange.exists none_of_kept)

@[expose] public section

/-! ## Regions -/

/-- **A cut's regions**: the frame, the public input, the IV, and at a push the slot. -/
theorem regions_cases {A : Cut2} (hrs : A.rs = rs0 ∨ A.rs = rsJ) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (A.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 2896) ∨ (r = 1 ∧ b = g 18 ∧ n = 48) ∨ (r = 2 ∧ b = g 19 ∧ n = 32) ∨
      (3 ≤ r ∧ A.rs = rsJ ∧ b = g 20 ∧ n = 24) := by
  rw [Cut.regions_get] at h
  rcases hrs with hrs | hrs <;> rw [hrs] at h <;> obtain _ | _ | _ | _ | r := r <;>
    simp [rs0, rsJ] at h <;> first
      | exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
      | exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
      | exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
      | exact .inr (.inr (.inr ⟨by omega, hrs, h.1.symm, h.2.symm⟩))

section
variable [Kraken.Labels] {x : Ctx}

/-- A byte of the frame, the public input or the IV. -/
def Mine (x : Ctx) (a : BitVec 64) : Prop := InFrag x.m0 2888 a ∨ Far x a

theorem Ok.mine_not_old (hx : Ok x) {a : BitVec 64} (h : Mine x a) : ¬ Old x a :=
  h.elim (fun h ↦ hx.near_not_old (hx.frag_near h)) far_not_old

theorem Ok.mine_mapped (hx : Ok x) {a : BitVec 64} (h : Mine x a) : (x.m0.dmem.get? a).isSome :=
  h.elim (fun h ↦ hx.ff.isSome hx.stk hx.S8 h) (fun h ↦ h.2.2)

theorem Ok.mine_not_out (hx : Ok x) {a : BitVec 64} (h : Mine x a) : ¬ x.Out a := by
  rcases h with h | h
  · exact fun ho ↦ (hx.ff.not_out hx.stk (X := fun _ ↦ False) (fun _ h ↦ h.elim) h) (by
      rcases ho with ho | ho
      · exact .inl ho
      · exact .inr (.inl ho))
  · exact fun ho ↦ hx.out_far ho h

/-- An `Old` byte is not the frame's. -/
theorem Ok.old_not_frag (hx : Ok x) {a : BitVec 64} (h : Old x a) : ¬ InFrag x.m0 2888 a := fun hf ↦
  hx.mine_not_old (.inl hf) h

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The bytes of a cut's first three regions are `Mine`.** -/
theorem Ok.region_mine (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) (hB : Base x g) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (A.regions g)[r]? = some (b, n)) (hr : r < 3) {i : Nat} (hi : i < n) :
    Mine x (b + BitVec.ofNat 64 i) := by
  rcases regions_cases hrs h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h3, -⟩
  · refine .inl ?_
    rw [base17 hA]
    exact inRange_add _ hi
  · rw [hB.piA]
    exact .inr (hx.read_far hx.pi_mem hi)
  · rw [hB.ivA]
    exact .inr (hx.read_far hx.iv_mem hi)
  · omega

/-- Region 0's base is the frame's. -/
theorem base0 {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) (d : MachineData) :
    (A.envAt k g d).base 0 = fragBase x.m0 := by
  have : (A.envAt k g d).regions[0]? = some (g 17, 2896) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get]
    rcases hrs with hrs | hrs <;> rw [hrs] <;> rfl
  rw [Env.base_eq this, base17 hA]

/-- Frame slot `o(%rsp)` is region 0's offset `o + 8`. -/
theorem frameAt_base {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) (d : MachineData) (o : Nat) :
    (A.envAt k g d).base 0 + BitVec.ofNat 64 (o + 8) = frameAt x.m0 o := by
  rw [base0 hA hrs, fragBase_add _ (by omega), Nat.add_sub_cancel]
  rfl

/-- **RSP at a call**: the frame's base. -/
theorem rsp_call {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) (h : S.reg .rsp = some (.ptr 0 0)) : rspOf d = fragBase x.m0 := by
  rw [show rspOf d = _ from hm.regs .rsp _ h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [base0 hA hrs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A register at a leaf, a frame slot's address. -/
theorem reg_frame {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {r : Reg64} {o : Nat} (h : S.reg r = some (.ptr 0 (o + 8 : Nat))) :
    reg d r = frameAt x.m0 o := by
  rw [show reg d r = _ from hm.regs r _ h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [← frameAt_base hA hrs st.data o]
  rfl

/-- A register at a leaf, a literal. -/
theorem reg_lit {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Reg64} {n : Nat}
    (h : S.reg r = some (.lit n)) : reg d r = BitVec.ofNat 64 n :=
  hm.regs r _ h

/-! ## The runtime at a leaf -/

/-- The bytes of the ranges `limW` of a cut whose region 3, if any, is a slot of the proof's block. -/
theorem Ok.limW_near (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {bl : List (BitVec 64 × Nat)}
    (hslot : A.rs = rsJ → ∀ i < 24, ProverAsm.Statement.TranscriptTier.InRegions bl (g 20 + BitVec.ofNat 64 i))
    {a : BitVec 64} (h : InLim (A.envAt k g st.data) limW a) :
    Near x a ∨ ProverAsm.Statement.TranscriptTier.InRegions bl a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' : q.1 = 0 ∧ q.2.2 ≤ 2896 ∨ q.1 = 3 ∧ q.2.2 ≤ 24 := by
    have : ∀ q ∈ limW, q.1 = 0 ∧ q.2.2 ≤ 2896 ∨ q.1 = 3 ∧ q.2.2 ≤ 24 := by unfold limW dirtyF; decide
    exact this q hq
  rcases hq' with ⟨h0, hle⟩ | ⟨h3, hle⟩
  · rw [h0] at hb
    rcases regions_cases hrs hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 17) (n := 2896) (a := a) (by omega) (by omega)
      refine .inl (hx.frag_near ?_)
      rw [base17 hA]; exact inRange_add _ hi
    all_goals omega
  · rw [h3] at hb
    rcases regions_cases hrs hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hJ, rfl, rfl⟩
    · omega
    · omega
    · omega
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 20) (n := 24) (a := a) (by omega) (by omega)
      exact .inr (hslot hJ i hi)

/-- **The runtime at a leaf** of a walk whose writes are in the frame and the slot, the slot a part of the proof's
block. -/
theorem Ok.leaf_rt (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {σc : RtState} {hv : VecHdr}
    (hr : RtB x σc hv st.data)
    (hslot : A.rs = rsJ → ∀ i < 24, ProverAsm.Statement.TranscriptTier.InRegions (hv.block 1) (g 20 + BitVec.ofNat 64 i))
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S limW = true) :
    RtB x σc hv d :=
  hr.keep hx (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun _ h ↦ hx.limW_near hA hrs hslot h

/-- **A word at a leaf** from the newest writes over it. -/
theorem wordAt_leaf {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o : Nat} (ho : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ t < 8, findWrite r (o + t) (S.mem ++ S.known) = some (v, t)) :
    WordAt d.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
  have hb' : ∀ t < 8, d.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 t) = some (byteOf (v.eval env) t) :=
    fun t ht ↦ by rw [addr_add]; exact byte_of_find hm hb (by omega) (hw t ht)
  exact ProverAsm.Transcript.X64Tier.wordAt_of_bytes hb'


/-! ## Calls -/

/-- The ghosts after `do_reserve_and_handle`: but the proof's capacity (50) and pointer (21), as before. -/
theorem gC_resV {env : Env} {d : MachineData} {j : Nat} (h50 : j ≠ 50) (h21 : j ≠ 21) :
    gC [] [] resV env d j = env.vars j := by
  have := gC_gok [] [] resV env d j (by simp [exOf, resV]; omega)
  simpa [sv, Sym.eval] using this

/-- The frame's word at `o(%rsp)` after a call, a ghost the call's memory results give. -/
theorem word_frame {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {d : MachineData} {o v : Nat}
    (h : WordAt d.dmem (frameAt x.m0 o) 8 v) :
    word d.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) = BitVec.ofNat 64 v := by
  rw [frameAt_base hA hrs st.data o, ProverAsm.Witness.X64.Lanes.Call.word_eq h.1, h.2]

/-- **`do_reserve_and_handle` on the proof's `Vec`**, called from a leaf of a walk from `A` with RSP the frame's
base: at `B` (`resV`: the ghosts 50 and 21 the `Vec`'s capacity and pointer), or at a stop. -/
theorem Ok.res_call (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {A B : Cut2}
    {Pa Pb : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no A Pa g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) (hB : Base x g)
    (hBrs : B.rs = rs0) (hBal : B.aliases = []) (hBbd : B.bounds = [])
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call reserveSym B.i))
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 1208))
    {σc : RtState} {hv : VecHdr} {bs : List UInt8}
    (hrsi : S.reg .rsi = some (.lit bs.length)) (hrdx : S.reg .rdx = some (.lit 24))
    {clim : List (Nat × Nat × Nat)} (hok : callOk2 [] [] resV A B 3 S limW clim [] = true)
    (hcl : (0, 1208, 1224) ∈ clim)
    (hcov : ∀ q ∈ A.dirty ++ limW ++ clim,
      (q.1 < 3 ∧ covered [] (exOf [] resV) A B q = true) ∨ (3 ≤ q.1 ∧ q.2.2 ≤ 24))
    (hslot : ∀ r b n, (A.regions g)[r]? = some (b, n) → 3 ≤ r → ∀ i < n,
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i) ∧ Old x (b + BitVec.ofNat 64 i))
    (hrt1 : RtB x σc hv st1.data) (hv1 : BytesVecAt σc st1.data.dmem (frameAt x.m0 1200) hv bs)
    (hdf1 : st1.data.df = false)
    (hPb : ∀ (g' : Nat → BitVec 64) (d : MachineData) (σ' : RtState) (h' : VecHdr),
      (∀ j, j ≠ 50 → j ≠ 21 → g' j = g j) → g' 50 = h'.cap → g' 21 = h'.ptr → RtB x σ' h' d →
      BytesAt d.dmem h'.ptr bs → bs.length + 24 ≤ h'.cap.toNat → d.df = false → Pb g' d) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', At2 k x.m0 8 x.Out no B Pb g' st2) ∨ AtStop st2) st1 := by
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 := rsp_call hA hrs hm hrsp
  have hdi : reg st1.data .rdi = frameAt x.m0 1200 := reg_frame hA hrs hm (o := 1200) hrdi
  have hlt : bs.length < 2 ^ 64 := by
    have := hv1.1.2.2.2
    have := hv.cap.isLt
    omega
  have hsi : (reg st1.data .rsi).toNat = bs.length := by
    rw [reg_lit hm hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 24 := reg_lit hm hrdx
  have hpre := hrt1.reserve_pre hx hk1 hdf1 hr1 hdi hsi hv1
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fragBase x.m0, 2896) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, ← base17 hA]
    rcases hrs with hrs | hrs <;> rw [hrs] <;> rfl
  refine (At2.callS hA hm hpc (hres σc hv bs) hpre rfl (σ := []) (res := []) (resM := resV) (p := 3)
    (lim := limW) (clim := clim) (cp := [])
    (Rc := fun a ↦ (x.Out a ∨ Unm x.m0 a) ∧ ¬ InLim (A.envAt k g st.data) clim a)
    hok fun st2 hpost ↦ ?_).mono fun st2 h ↦ h.elim (fun h ↦ .inl ⟨_, h⟩) .inr
  obtain ⟨σ', h', hrt2, hv2, hcap, hsv, hdf2, hso⟩ := hrt1.reserve_post hx hk1 hr1 hdi hpost
  rw [hdx, BitVec.toNat_ofNat] at hcap
  have hg50 : gC [] [] resV (A.envAt k g st.data) st2.data 50 = h'.cap := by
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (1200 + 8)) = _
    rw [word_frame hA hrs hv2.1.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hg21 : gC [] [] resV (A.envAt k g st.data) st2.data 21 = h'.ptr := by
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (1208 + 8)) = _
    have hw := hv2.1.2.1
    rw [show frameAt x.m0 1200 + 8#64 = frameAt x.m0 1208 by
      unfold frameAt ProverAsm.Statement.Commit.off; rw [addr_add]] at hw
    rw [word_frame hA hrs hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨hso.mono fun p hp ↦ ?_, fun a h ↦ h.1, fun r b n hb i hi hrc ↦ ?_, hsv.2, hsv.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by rw [hBrs]; decide), (by rw [hBal]; simp), (by rw [hBbd]; simp),
    (fun a ha ↦ ?_),
    hPb _ st2.data σ' h' (fun j h1 h2 ↦ gC_resV h1 h2) hg50 hg21 hrt2 hv2.2.2 hcap hdf2⟩
  · by_cases hc : InLim (A.envAt k g st.data) clim p
    · exact .inl hc
    refine .inr (.inl ⟨?_, hc⟩)
    rcases hp with h1 | h1 | h1 | h1
    · refine absurd (ProverAsm.Transcript.X64Tier.inLim_of_mem hcl ?_) hc
      rw [← frameAt_base hA hrs st.data 1200, base0 hA hrs] at h1
      exact inLim_off (o := 1208) (n := 16) hb0 (hA.wf.noWrap _ _ _ hb0) (by omega) h1
    · exact .inl (hx.callee_out hx.sr hr1 h1)
    · exact .inl (.inl h1)
    · exact .inr h1
  · by_cases hr3 : r < 3
    · have hmine := hx.region_mine hA hrs hB hb hr3 hi
      rcases hrc.1 with h1 | h1
      · exact hx.mine_not_out hmine h1
      · exact hx.mine_not_old hmine (.inr h1)
    · exact hrc.2 (hslot r b n hb (by omega) i hi).1
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · rcases hcov q hq with ⟨hq3, hc⟩ | ⟨hq3, hle⟩
      · exact .inl (covered_spec (gC_gok [] [] resV _ st2.data) hc ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
      · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
        obtain ⟨-, -, -, hsz⟩ := (regions_cases hrs hb').resolve_left (by omega) |>.resolve_left (by omega)
          |>.resolve_left (by omega)
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (a := a) (by omega) (by omega)
        rcases (hslot q.1 b sz hb' hq3 i hi).2 with h | h
        · exact .inr (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inr h))
    · exact ha.elim


/-! ## Edges -/

/-- The slot's base after the edge into scalar `j`'s push. -/
theorem gOf_σS20 {env : Env} {j : Nat} :
    gOf (σS j) env 20 = env.vars 21 + BitVec.ofNat 64 (24 * (j - 1)) := by
  unfold σS gOf sv
  by_cases hj : j = 1
  · subst hj; simp [Sym.eval]
  · simp [hj, Sym.eval, BinOp.apply]

theorem gOf_σS {env : Env} {j i : Nat} (hi : i ≠ 20) : gOf (σS j) env i = env.vars i := by
  have h : (i == 20) = false := by simp [hi]
  unfold σS gOf sv
  simp only [List.lookup, h]
  rfl

theorem gOf_nil {env : Env} {i : Nat} : gOf [] env i = env.vars i := rfl

omit [Host] in
/-- The slot alias holds: the block `24 (j - 1)` bytes before the slot. -/
theorem slot_alias {b : BitVec 64} {j : Nat} (hj : 1 ≤ j) :
    b = b + BitVec.ofNat 64 (24 * (j - 1)) + BitVec.ofInt 64 (-(24 * ((j : Int) - 1))) := by
  have : (24 * ((j : Int) - 1)) = ((24 * (j - 1) : Nat) : Int) := by push_cast [Nat.cast_sub hj]; ring
  rw [this, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
    BitVec.add_zero]

/-- The proof's block's bytes, at a cut with the runtime at `RtB` and the proof's `Vec` at ghosts 50 and 21:
`Old`, live and mapped. -/
theorem RtB.blk_byte {σc : RtState} {d : MachineData} {g : Nat → BitVec 64} (hr : RtB x σc ⟨g 50, g 21⟩ d)
    {i : Nat} (hi : i < (g 50).toNat) :
    Old x (g 21 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (g 21 + BitVec.ofNat 64 i)).isSome ∧
      (g 21).toNat + (g 50).toNat ≤ 2 ^ 64 := by
  have hb : (g 21, 1 * (g 50).toNat) ∈ (VecHdr.block ⟨g 50, g 21⟩ 1) :=
    by rw [ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt hi]; exact List.mem_singleton_self _
  have hl := hr.blk_live hb
  have hm := hr.1.2.1.2.2 _ hl
  refine ⟨(hr.2.2.2.2.2 _ hb).2 i (by simpa using hi), hm.1 i (by simpa using hi), by simpa [NoWrap] using hm.2.1⟩

/-- **An edge of the chain**, from a cut with the runtime at `RtB`, to `B`: the stop's cut (no new region) or
a push's (its slot, region 3, `24 (j - 1)` bytes into the proof's block). -/
theorem Ok.edge (hx : Ok x) {A B : Cut2} {Pa Pb : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no A Pa g st)
    (hrs : A.rs = rs0 ∨ A.rs = rsJ) (hB : Base x g) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOkF 18 σ A B 3 S limW = true)
    (hcov : ∀ q ∈ A.dirty ++ limW, (q.1 = 0 ∧ covered σ [] A B q = true) ∨ (q.1 = 3 ∧ q.2.2 ≤ 24))
    (hslotA : A.rs = rsJ → ∀ i < 24, Old x (g 20 + BitVec.ofNat 64 i))
    {σc : RtState} (hrt1 : RtB x σc ⟨g 50, g 21⟩ st1.data) (hBbd : B.bounds = [])
    (hBs : (B.rs = rs0 ∧ σ = [] ∧ B.aliases = []) ∨ (∃ j, 1 ≤ j ∧ B.rs = rsJ ∧ B.born = [3] ∧ σ = σS j ∧
      B.aliases = [slotAlias j] ∧ 24 * j ≤ (g 50).toNat))
    (hP : Pb (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k x.m0 8 x.Out no B Pb (gOf σ (A.envAt k g st.data)) st1 := by
  have hg : ∀ i, i ≠ 20 → gOf σ (A.envAt k g st.data) i = g i := fun i hi ↦ by
    rcases hBs with ⟨-, rfl, -⟩ | ⟨j, -, -, -, rfl, -⟩
    · rfl
    · exact gOf_σS hi
  -- B's first three regions are A's
  have hreg : ∀ r < 3, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = (A.regions g)[r]? := fun r hr ↦ by
    have hBr : B.rs = rs0 ∨ B.rs = rsJ := hBs.elim (fun h ↦ .inl h.1) fun ⟨_, _, h, _⟩ ↦ .inr h
    rw [Cut.regions_get, Cut.regions_get]
    obtain _ | _ | _ | r := r
    · rcases hrs with h1 | h1 <;> rcases hBr with h2 | h2 <;> rw [h1, h2] <;>
        simp [rs0, rsJ, hg 17 (by decide)]
    · rcases hrs with h1 | h1 <;> rcases hBr with h2 | h2 <;> rw [h1, h2] <;>
        simp [rs0, rsJ, hg 18 (by decide)]
    · rcases hrs with h1 | h1 <;> rcases hBr with h2 | h2 <;> rw [h1, h2] <;>
        simp [rs0, rsJ, hg 19 (by decide)]
    · omega
  refine hA.nextFO hm hpc hok ?_ ?_ (by rw [hBbd]; simp) ?_ hP
  · rcases hBs with ⟨hBr, -, -⟩ | ⟨j, hj, hBr, hborn, rfl, -, hcap⟩
    · exact fresh2_none (by rw [hBr]; decide)
    have h20 : gOf (σS j) (A.envAt k g st.data) 20 = g 21 + BitVec.ofNat 64 (24 * (j - 1)) := gOf_σS20
    have hb3 : (B.regions (gOf (σS j) (A.envAt k g st.data)))[3]? = some (g 21 + BitVec.ofNat 64 (24 * (j - 1)), 24) := by
      rw [Cut.regions_get, hBr, ← h20]; rfl
    have hbyte : ∀ i < 24, Old x (g 21 + BitVec.ofNat 64 (24 * (j - 1)) + BitVec.ofNat 64 i) ∧
        (st1.data.dmem.get? (g 21 + BitVec.ofNat 64 (24 * (j - 1)) + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
      rw [addr_add]
      have := hrt1.blk_byte (i := 24 * (j - 1) + i) (by omega)
      exact ⟨this.1, this.2.1⟩
    have hnw := (hrt1.blk_byte (i := 0) (by omega)).2.2
    refine fresh2_new (by rw [hBr]; rfl) (by rw [hborn]; simp) hb3 (fun i hi ↦ (hbyte i hi).2)
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun r2 b2 n2 hne hr2 _ ↦ ?_)
      (fun i hi ↦ ?_)
    · have hr23 : r2 < 3 := by
        have := regions_lt hr2
        rw [hBr] at this
        simp [rsJ, rs0] at this
        omega
      rw [hreg r2 hr23] at hr2
      have hn2 : 0 < n2 := by
        rcases regions_cases hrs hr2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩ <;> omega
      have hnw2 := hA.wf.noWrap _ _ _ hr2
      refine ProverAsm.Transcript.X64Tier.apart_of_bytes (by decide) hn2
        (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun i hi hin ↦ ?_
      obtain ⟨i2, hi2, he⟩ := InRange.exists hin
      exact hx.mine_not_old (he ▸ hx.region_mine hA hrs hB hr2 hr23 hi2) (hbyte i hi).1
    · rcases (hbyte i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  · rcases hBs with ⟨-, -, hal⟩ | ⟨j, hj, hBr, -, rfl, hal, -⟩
    · intro q hq
      rw [hal] at hq
      cases hq
    · intro q hq
      rw [hal, List.mem_singleton] at hq
      subst hq
      have hb3 : (B.envAt k (gOf (σS j) (A.envAt k g st.data)) st1.data).regions[3]? =
          some (gOf (σS j) (A.envAt k g st.data) 20, 24) := by
        show (B.regions _)[3]? = _
        rw [Cut.regions_get, hBr]; rfl
      show gOf (σS j) (A.envAt k g st.data) 21 =
        (B.envAt k (gOf (σS j) (A.envAt k g st.data)) st1.data).base 3 + BitVec.ofInt 64 (-(24 * ((j : Int) - 1)))
      rw [Env.base_eq hb3, gOf_σS20, gOf_σS (by decide)]
      exact slot_alias hj
  · rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | ha)
    · rcases hcov q hq with ⟨-, hc⟩ | ⟨hq3, hle⟩
      · exact .inl (covered_spec (fun i _ ↦ rfl) hc ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
      · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
        rw [hq3] at hb'
        obtain ⟨-, hJ, rfl, rfl⟩ := (regions_cases hrs hb').resolve_left (by omega) |>.resolve_left (by omega)
          |>.resolve_left (by omega)
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 20) (n := 24) (a := a) (by omega) (by omega)
        rcases hslotA hJ i hi with h | h
        · exact .inr (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inr h))
    · exact ha.elim

end

end

end ProverAsm.Witness.X64.Glue.Announce
