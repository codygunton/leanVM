module

public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Cuts
public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Hash.TableFrame
public import ProverAsm.Model.HashTable.Rehash
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0

/-!
# The seeds' `reserve_rehash` on the empty table, x86v3clmul

`Prediction::args` reserves room for all of a prediction's arguments in the table it has just made,
hashbrown's static empty one, so its two calls of `reserve_rehash::<(u32, Cell)>` find a table without a
block. There the code only calls `fallible_with_capacity` and copies the new header: half the empty
table's capacity is 0, so the in-place rehash needs `items + add ≤ 0`; there is no entry to move and no
block to free. `SeedsReserveSpec` is `SeedsRehashSpec`'s pre and post under that precondition and
`0 < add < 2^32`, its only stop an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args.Seeds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent RtAt oldOk_nil frameRs objAddrs NoH WrIn entry_at entry_regions
  regions_ent rtpre_callee scratch_out handed_up exit_rt wordAt_leaf handed_kept apart_of_disj okq g0)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub unm_of_kept)
open ProverX64V3Clmul.Hash (add64 eM eB eC eC1 eH eC1_eval capS_eval shr_nat ite_nat le_eval toNat_add_of
  toNat_lt64 word_at FallibleFor)
open ProverX64V3Clmul.HashCap (holeKept_frame holeKept_trans)
open ProverX64V3Clmul.Execute.ExecuteCellClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- **The seeds' `reserve_rehash` on a table without a block**: `SeedsRehashSpec`'s pre and post for
`0 < add < 2^32`, the only stop an allocation failure. -/
def SeedsReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ add σ ctrl (t : RawTable Nat Cell) mp, t.mask = 0 → 0 < add → add < 2 ^ 32 →
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! seedsRehashLabel)
      (TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = add) rt S σ ctrl t mp)
      (fun m m' ↦ TablePost 40 seedEntryAt foldHash add rt S σ ctrl t mp m m' ∧ HoleKept m m')

/-! ## The walks -/

sym_walk wEntry := run code (jumpTable code) inPlace entry.i entry.S
sym_walk wPost := run code (jumpTable code) old post.i post.S

/-- The items and `add` more. -/
abbrev nS : Sym := .bin .add .W64 (.load 1 24 8) (.var 4)

/-- They are at most half the capacity. -/
abbrev inS : SBool := .or (.cmp .ult .W64 nS eH) (.cmp .eq .W64 nS eH)

/-- The capacity asked for. -/
abbrev rS : Sym := .ite (.or (.cmp .ult .W64 eC1 nS) (.cmp .eq .W64 eC1 nS)) nS eC1

/-- **The facts after `fallible_with_capacity`**: an empty table of `EMPTY` bytes with room for `add`
entries, its block handed out. -/
def P32 [Kraken.Labels] (rt : Runtime) (S add : Nat) (σ0 : RtState) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ g 20 = 0 ∧ g 21 = 0 ∧ ∃ σ' : RtState, ∃ mask : Nat,
    RtAt rt σ0 m0 [] σ' d ∧ (g 25).toNat = mask ∧ (g 26).toNat = capOf mask ∧
    (∃ b, mask + 1 = 2 ^ b) ∧ 3 ≤ mask ∧ add ≤ capOf mask ∧ (g 24).toNat % 16 = 0 ∧
    (∀ j < mask + 1 + 16, d.dmem.get? (g 24 + BitVec.ofNat 64 j) = some ctrlEmpty) ∧
    Handed S σ0 σ' (fun _ ↦ False) m0 d (g 24 - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)))
      (ctrlOff 40 (mask + 1) + mask + 1 + 16) ∧
    σ'.live = (g 24 - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)), ctrlOff 40 (mask + 1) + mask + 1 + 16) :: σ0.live

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {add : Nat}

/-- **On the empty table** the sum does not carry, does not fit in half the capacity, and `add` is the
capacity asked for. -/
theorem vals (hM : (eM.eval env).toNat = 0) (hI : (Sym.load 1 24 8).eval env = 0#64)
    (h4 : (env.vars 4).toNat = add) (h0 : 0 < add) :
    (SBool.cmp .addC .W64 (.load 1 24 8) (.var 4)).eval env = false ∧ inS.eval env = false ∧
      (rS.eval env).toNat = add := by
  have hn : (nS.eval env).toNat = add := by
    show (BinOp.apply .add .W64 ((Sym.load 1 24 8).eval env) (env.vars 4)).toNat = _
    rw [add64, hI, BitVec.zero_add, h4]
  have hh : (eH.eval env).toNat = 0 := by
    have h := shr_nat ((Sym.ite (.cmp .ult .W64 eM (.lit 8)) eM eC).eval env) (n := 1) (by decide)
    rw [capS_eval hM (by decide)] at h
    exact h
  have hc := eC1_eval hM (by decide)
  refine ⟨ProverX64V3Clmul.HashCap.addC_of ?_, ?_, ?_⟩
  · show ((Sym.load 1 24 8).eval env).toNat + (env.vars 4).toNat < 2 ^ 64
    rw [hI]
    have := (env.vars 4).isLt
    simpa using this
  · rw [show inS.eval env = _ from le_eval, hn, hh]
    exact decide_eq_false (by omega)
  · rw [show (rS.eval env).toNat = _ from ite_nat,
      show (SBool.or (.cmp .ult .W64 eC1 nS) (.cmp .eq .W64 eC1 nS)).eval env = _ from le_eval, hn, hc]
    have : capOf 0 + 1 ≤ add := by unfold capOf; simp only [Nat.zero_lt_succ, ↓reduceIte]; omega
    rw [decide_eq_true this]
    rfl

omit [Kraken.Labels] in
/-- `test r, r` of a zero. -/
theorem tst_zero {x : BitVec 64} (h : x = 0#64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true := by
  subst h
  decide +kernel

end

variable [Host] {k : Nat} {rt : Runtime} {S add : Nat} {σ : RtState} {ctrl : BitVec 64}
  {t : RawTable Nat Cell} {mp : Nat → Option Cell} {m0 : MachineData}

/-- The precondition the calls meet. -/
abbrev Pre (rt : Runtime) (S add : Nat) (σ : RtState) (ctrl : BitVec 64) (t : RawTable Nat Cell)
    (mp : Nat → Option Cell) (m : MachineData) : Prop :=
  TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = add) rt S σ ctrl t mp m

/-- **The entry**: `fallible_with_capacity` for `add` entries; the in-place rehash is out of reach. -/
theorem entry_step (h : Pre rt (S + 112) add σ ctrl t mp m0) (hm0 : t.mask = 0) (h0 : 0 < add) (h32 : add < 2 ^ 32)
    (hp : Placed code k) (hfc : FallibleFor AtAllocFailure (2 ^ 34) rt S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ g, At2 k m0 112 (Out σ (S + 112) 112 m0 []) NoH post (P32 rt (S + 112) add σ m0) g st) ∨
        AtAllocFailure st) ⟨m0, Host.addrOf k⟩ := by
  have hF := ProverX64V3Clmul.Hash.fpre_of_table h
  obtain ⟨hdf, hrt, htab, hrep, -, -, -, -, -, hadd⟩ := h
  have hadd : (reg m0 .rsi).toNat = add := hadd
  obtain ⟨hi0, -, -⟩ := hrep.empty hm0
  have hA : At2 k m0 112 (Out σ (S + 112) 112 m0 []) NoH entry (fun _ d => d.df = false) (g0 112 m0)
      ⟨m0, Host.addrOf k⟩ := entry_at 32 [] hF (oldOk_nil _ _ _) (by omega)
  have he : (entry.envAt k (g0 112 m0) m0).regions = frameRs 112 objs m0 := entry_regions 112 objs 32 [] m0
  have hb0 : (entry.envAt k (g0 112 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := by
    rw [he]; rfl
  have b0 := Env.base_eq hb0
  have b1 : (entry.envAt k (g0 112 m0) m0).base 1 = reg m0 .rdi := Env.base_eq (n := 32) (by rw [he]; rfl)
  have hM : eM.eval (entry.envAt k (g0 112 m0) m0) = 0#64 := by
    have := ProverX64V3Clmul.Pool.Fixups.load_eval (env := entry.envAt k (g0 112 m0) m0) (r := 1) (off := 8) (n := 8)
      (v := t.mask) (by rw [b1]; exact htab.mask)
    rwa [hm0] at this
  have hI : (Sym.load 1 24 8).eval (entry.envAt k (g0 112 m0) m0) = 0#64 := by
    have := ProverX64V3Clmul.Pool.Fixups.load_eval (env := entry.envAt k (g0 112 m0) m0) (r := 1) (off := 24) (n := 8)
      (v := t.items) (by rw [b1]; exact htab.items)
    rwa [hi0] at this
  obtain ⟨hc1, hc2, hr⟩ := vals (by rw [hM]; rfl) hI (add := add)
    (by rw [show (entry.envAt k (g0 112 m0) m0).vars 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact hadd) h0
  refine At2.walk hp hA (cuts := inPlace) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (hc1.symm.trans hc.1) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc2.symm.trans hc.2.1) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc2.symm.trans hc.2.2.1) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc2.symm.trans hc.2.2.1) (by decide), fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 112 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 112 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 112)]) (by decide +kernel)
  have hL : ([(0, 0, 112)] : List (Nat × Nat × Nat)).all (okq 112 objs [1]) = true := by decide
  have hrt1 : RtAt rt σ m0 [] σ st1.data := by
    have h0 : RtAt rt σ m0 [] σ m0 := ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1, fun _ ho ↦ .inl ho⟩
    exact h0.frame hso1 hk1
      (fun a h ↦ ProverX64V3Clmul.Shim.Callees.inLim_ent hF (oldOk_nil _ _ _) (by omega) he hL h)
      (ProverX64V3Clmul.Shim.Callees.inLim_not_got hF (by omega) he hL)
  have hhole1 : HoleKept m0 st1.data := holeKept_frame (fun _ _ h ↦ h) hso1 fun a h ↦ .inl
    (ProverX64V3Clmul.Shim.Callees.inLim_ent hF (oldOk_nil _ _ _) (by omega) he hL h).1
  have hPc := rtpre_callee hF (Sf := S) (Nat.le_refl _) (by decide) hrsp hk1 hrt1.1 hrt1.2.2.1
  -- the out words, in the frame
  obtain ⟨hS0, hS1, -⟩ := hrt.1
  have hlo := rsp_sub (x := rspOf m0) (n := 112) (by omega)
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 32 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 32) rfl]
    show (entry.envAt k (g0 112 m0) m0).base 0 + BitVec.ofInt 64 32 = _
    rw [b0]; rfl
  have hon : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 112 + 32 := by
    rw [hrdi, toNat_add_ofNat _ _ (by omega), hlo]
  have hfr := (regions_ent hF (oldOk_nil _ _ _) (by omega) he hb0).2
  have hout : ∀ {p}, InRange (reg st1.data .rdi) 32 p → ∃ i < 32,
      p = rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 (32 + i) := fun {p} hp ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' (by unfold NoWrap; omega) hp
    exact ⟨i, hi, by rw [hrdi, addr_add]⟩
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 40 := hm.regs .rsi (.lit 40) rfl
  have hsz : (reg st1.data .rsi).toNat = 40 := by rw [hrsi]; rfl
  have hrdx : (reg st1.data .rdx).toNat = add := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx rS rfl]; exact hr
  refine Eventually.mono (ProverX64V3Clmul.Hash.call_stop (B := post) (H' := NoH) (P' := P32 rt (S + 112) add σ m0)
    hA hm hpc (hfc σ)
    ⟨⟨hm.df.trans hdf, hPc, fun i hi ↦ ?_, by unfold NoWrap; omega, fun p hp ↦ ?_, fun l hl i hi hx ↦ ?_, by omega⟩,
      by omega, by omega⟩ rfl (σ := [(20, eM), (21, .load 1 24 8)]) (res := [])
    (resM := [(0, 32, 24), (0, 40, 25), (0, 48, 26)]) (p := 2) (lim := [(0, 0, 112)]) (clim := [(0, 32, 64)])
    (Rc := fun a => σ.own a ∨ scratch st1.data S a ∨ (st1.data.dmem.get? a).isNone) (by decide +kernel) ?_)
    fun st2 h2 ↦ h2.imp_left fun h2 ↦ ⟨_, h2⟩
  · rw [hrdi, addr_add]
    exact hk1 _ (hfr (32 + i) (by omega)).1
  · obtain ⟨i, hi, rfl⟩ := hout hp
    refine ⟨fun hx ↦ (hfr (32 + i) (by omega)).2 (.inl hx), fun hx ↦ ?_⟩
    unfold scratchRet at hx
    rw [hrsp, inRange_iff (by rw [rsp_sub (by omega), hlo]; omega), rsp_sub (by omega), hlo,
      toNat_add_ofNat _ _ (by omega), hlo] at hx
    omega
  · obtain ⟨j, hj, he'⟩ := hout hx
    refine hrt.2.2.2.2.2 l hl i hi ?_
    unfold scratchRet
    rw [he', inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rintro st2 ⟨hdf2, hhk, σ', nctrl, mask, hpost, hown, hw0, hw8, hw16, -, hpow, h3, hcap, -, hal, hct, hh, hlive⟩
  rw [hsz] at hh hlive
  rw [hrdx] at hcap
  rw [hrdi] at hpost hw0 hw8 hw16
  have hmask : mask < 2 ^ 63 := by
    have : _ + (ctrlOff 40 (mask + 1) + mask + 1 + 16) ≤ 2 ^ 64 := hh.2.1
    unfold ctrlOff at this
    omega
  have hcl : capOf mask ≤ mask + 1 := by unfold capOf; split <;> omega
  have g24 : gC [(20, eM), (21, .load 1 24 8)] [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)]
      (entry.envAt k (g0 112 m0) m0) st2.data 24 = nctrl := by
    apply BitVec.eq_of_toNat_eq
    show (word st2.data.dmem ((entry.envAt k (g0 112 m0) m0).base 0 + BitVec.ofNat 64 32)).toNat = _
    rw [b0]
    exact word_at hw0 nctrl.isLt
  have g25 : (gC [(20, eM), (21, .load 1 24 8)] [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)]
      (entry.envAt k (g0 112 m0) m0) st2.data 25).toNat = mask := by
    show (word st2.data.dmem ((entry.envAt k (g0 112 m0) m0).base 0 + BitVec.ofNat 64 40)).toNat = _
    rw [b0]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hw8
    exact word_at hw8 (by omega)
  have g26 : (gC [(20, eM), (21, .load 1 24 8)] [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)]
      (entry.envAt k (g0 112 m0) m0) st2.data 26).toNat = capOf mask := by
    show (word st2.data.dmem ((entry.envAt k (g0 112 m0) m0).base 0 + BitVec.ofNat 64 48)).toNat = _
    rw [b0]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at hw16
    exact word_at hw16 (by omega)
  refine ⟨CallEff.of_rtpost_in hpost hk1 (fun a ha ↦ .inl (.inl ha))
      (fun a ha ↦ .inl (scratch_out hF (Nat.le_refl _) hrsp ha)) (fun a ha ↦ ?_)
      (fun r b n hr i hi ↦ hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h ↦ ?_),
    fresh2_none (Nat.le_refl 2), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq), fun a ha ↦ ?_, ?_⟩
  · rw [← hrdi] at ha
    obtain ⟨i, hi, rfl⟩ := hout ha
    refine ⟨(0, 32, 64), List.mem_singleton_self _, _, 120, hb0, ?_, ?_⟩ <;>
      rw [toNat_add_ofNat _ _ (by omega)] <;> simp only <;> omega
  · have hent := (regions_ent hF (oldOk_nil _ _ _) (by omega) he hr).2 i hi
    exact h.elim (fun h ↦ hent.2 (.inl h)) fun h ↦ hent.2 (scratch_out hF (Nat.le_refl _) hrsp h)
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · refine .inl ⟨(0, 0, 112), List.mem_cons_self, ?_⟩
      have hq' : q = (0, 0, 112) ∨ q = (0, 32, 64) := by
        have : q ∈ ([(0, 0, 112), (0, 32, 64)] : List (Nat × Nat × Nat)) := hq
        simpa using this
      have hb' : (post.regions (gC [(20, eM), (21, .load 1 24 8)] [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)]
          (entry.envAt k (g0 112 m0) m0) st2.data))[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := hb0
      rcases hq' with rfl | rfl
      · obtain ⟨rfl, rfl⟩ : rspOf m0 - BitVec.ofNat 64 112 = b ∧ 120 = sz := by
          simpa using hb0.symm.trans hb
        exact ⟨_, _, hb', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ : rspOf m0 - BitVec.ofNat 64 112 = b ∧ 120 = sz := by
          simpa using hb0.symm.trans hb
        exact ⟨_, _, hb', by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega⟩
    · exact h.elim
  · refine ⟨hdf2, holeKept_trans hhole1 hhk, hM, hI, σ', mask,
      ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩, g25, g26, hpow, h3, hcap, ?_, ?_, ?_, ?_⟩
    · rcases hown a ha with h | h
      · exact .inl h
      · exact .inr (.inl (ProverAsm.Runtime.X64.FinishGrow.unm_of_kept hk1 h))
    all_goals rw [g24]
    · exact hal
    · exact hct
    · exact handed_up hF (oldOk_nil _ objs m0) (G := fun _ ↦ False) (G' := fun _ ↦ False) (fun _ h ↦ h)
        (fun _ h ↦ h.elim) hk1 hh
    · exact hlive

/-- **After the call**: the new header, the return. -/
theorem post_step (h : Pre rt (S + 112) add σ ctrl t mp m0) (hm0 : t.mask = 0) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ (S + 112) 112 m0 []) NoH post (P32 rt (S + 112) add σ m0) g st) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      TablePost 40 seedEntryAt foldHash add rt (S + 112) σ ctrl t mp m0 st.data ∧ HoleKept m0 st.data) st := by
  have hF := ProverX64V3Clmul.Hash.fpre_of_table h
  obtain ⟨-, hrt0, htab, hrep, -, -, hdisj, hownH, -, -⟩ := h
  obtain ⟨hi0, -, hemp⟩ := hrep.empty hm0
  obtain ⟨hdf, hhole, h20, h21, σ', mask, hrt, h25, h26, hpow, h3, hcap, hal, hct, hH, hlive⟩ := hA.p
  have he : (post.envAt k g st.data).regions = frameRs 112 objs m0 := by
    show [(g 17, 120), (g 5, 32)] = _
    rw [hA.fixed.base_eq, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
    rfl
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 32) := by rw [he]; rfl
  have h24 : ¬(g 24 = 0#64) := fun h0 ↦ by
    have : _ + (ctrlOff 40 (mask + 1) + mask + 1 + 16) ≤ 2 ^ 64 := hH.2.1
    rw [h0, BitVec.zero_sub, BitVec.toNat_neg, BitVec.toNat_ofNat] at this
    have h1 : ctrlOff 40 (mask + 1) < 2 ^ 64 := by omega
    have h2 : 0 < ctrlOff 40 (mask + 1) := by unfold ctrlOff; omega
    omega
  have t21 := tst_zero h21
  have t24 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 24) (g 24)) (BitVec.ofNat 64 0) = false := by
    rw [ProverX64V3Clmul.Hash.and64, BitVec.and_self, ProverAsm.Commit.X64.eq_toNat]
    exact decide_eq_false fun h ↦ h24 (BitVec.eq_of_toNat_eq h)
  have t20 := tst_zero h20
  refine At2.walk hp hA (cuts := old) (jt := jumpTable code) wPost ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (t24.symm.trans hc.1) (by decide), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      fun _ ⟨_, hc, _⟩ ↦ absurd (t20.symm.trans hc.1) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (t21.symm.trans hc.1) (by decide), trivial⟩
  obtain ⟨h1, h2, hdf', hrt', hpost, hsoE, hk⟩ := exit_rt hF (oldOk_nil _ _ _) (by omega) (wr := [1]) hA he hm hpc
    (lim := [(0, 24, 32), (1, 0, 24)]) (by decide +kernel) (by decide) (by decide) hdf hrt
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 24, 32), (1, 0, 24)]) (by decide +kernel)
  have hwr : ∀ {a}, WrIn objs [1] m0 a → InRange (reg m0 .rdi) 32 a := fun h ↦
    ProverX64V3Clmul.Shim.Callees.wrIn_one.1 h
  have hw0 := wordAt_leaf hm (r := 1) (off := 0) (v := .var 24) hb1 (by decide) (by decide +kernel)
  have hw8 := wordAt_leaf hm (r := 1) (off := 8) (v := .var 25) hb1 (by decide) (by decide +kernel)
  have hw16 := wordAt_leaf hm (r := 1) (off := 16) (v := .bin .sub .W64 (.var 26) (.var 21)) hb1 (by decide)
    (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have hw0' : WordAt st'.data.dmem (reg m0 .rdi) 8 (g 24).toNat := hw0
  have hw8' : WordAt st'.data.dmem (reg m0 .rdi + 8#64) 8 mask := by
    rw [show ((Sym.var 25).eval (post.envAt k g st.data)).toNat = mask from h25] at hw8
    exact hw8
  have hw16' : WordAt st'.data.dmem (reg m0 .rdi + 16#64) 8 (capOf mask) := by
    have e : ((Sym.bin .sub .W64 (.var 26) (.var 21)).eval (post.envAt k g st.data)).toNat = capOf mask := by
      show (BinOp.apply .sub .W64 (g 26) (g 21)).toNat = _
      rw [ProverX64V3Clmul.Hash.sub64, h21, show g 26 - 0 = g 26 from BitVec.sub_zero _, h26]
    rw [e] at hw16
    exact hw16
  -- the header's bytes are the function's, the frame apart
  have hhdr := (regions_ent hF (oldOk_nil _ _ _) (by omega) he hb1)
  have hap := (ProverX64V3Clmul.Shim.Callees.frame_facts hF (oldOk_nil _ _ _) (fsz := 112) (by omega)).2
  have hap1 : Apart (rspOf m0 - BitVec.ofNat 64 112) 120 (reg m0 .rdi) 32 :=
    (List.pairwise_cons.1 hap).1 _ List.mem_cons_self
  have hhn : NoWrap (reg m0 .rdi) 32 := hhdr.1
  have hw24 : WordAt st'.data.dmem (reg m0 .rdi + 24#64) 8 0 := by
    rw [← hi0]
    refine htab.items.of_agree fun i hi ↦ ?_
    have hx : (reg m0 .rdi + BitVec.ofNat 64 (24 + i)).toNat = (reg m0 .rdi).toNat + (24 + i) :=
      toNat_add_ofNat _ _ (by unfold NoWrap at hhn; omega)
    unfold Apart at hap1
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add, hso _ ?_]
    · refine hA.frame _ fun hw ↦ ?_
      rcases hw with ⟨q, hq, b, sz, hb, h1, h2⟩ | hw | hw | hw
      · obtain rfl : q = (0, 0, 112) := List.mem_singleton.1 hq
        obtain ⟨rfl, rfl⟩ : rspOf m0 - BitVec.ofNat 64 112 = b ∧ 120 = sz := by
          have : (post.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := by
            rw [he]; rfl
          simpa using this.symm.trans hb
        simp only at h1 h2
        omega
      · exact hw
      · exact (hhdr.2 (24 + i) (by omega)).2 hw
      · have := (hhdr.2 (24 + i) (by omega)).1
        unfold Unm at hw
        rw [Option.isNone_iff_eq_none.mp hw] at this
        cases this
    · rintro ⟨q, hq, b, sz, hb, h1, h2⟩
      have hq' : q = (0, 24, 32) ∨ q = (1, 0, 24) := by simpa using hq
      rcases hq' with rfl | rfl
      · obtain ⟨rfl, rfl⟩ : rspOf m0 - BitVec.ofNat 64 112 = b ∧ 120 = sz := by
          have : (post.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := by
            rw [he]; rfl
          simpa using this.symm.trans hb
        simp only at h1 h2
        omega
      · obtain ⟨rfl, rfl⟩ : reg m0 .rdi = b ∧ 32 = sz := by simpa using hb1.symm.trans hb
        simp only at h2
        omega
  -- the block
  have hcadr : ∀ j, g 24 + BitVec.ofNat 64 j =
      g 24 - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)) + BitVec.ofNat 64 (ctrlOff 40 (mask + 1) + j) := fun j ↦ by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hne : ∀ i < ctrlOff 40 (mask + 1) + mask + 1 + 16,
      ¬Ent σ (S + 112) 112 m0 [] (g 24 - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)) + BitVec.ofNat 64 i) :=
    fun i hi hE ↦ by
      rcases (hH.2.2 i hi).1 with hx | hx | hx
      · exact hE.2 (.inl hx)
      · have := hE.1
        rw [Option.isNone_iff_eq_none.mp hx] at this
        cases this
      · exact hx
  have hct' : ∀ j < mask + 1 + 16, st'.data.dmem.get? (g 24 + BitVec.ofNat 64 j) = some ctrlEmpty := fun j hj ↦ by
    rw [hsoE _ (by rw [hcadr]; exact hne _ (by omega)), hct j hj]
  have hH' := handed_kept hH hk
  have hmne : mask ≠ 0 := by omega
  have hbl : block 40 (g 24) mask =
      [(g 24 - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)), ctrlOff 40 (mask + 1) + mask + 1 + 16)] := by
    unfold block; rw [ite_eq_right hmne]
  have hold : block 40 ctrl t.mask = [] := by unfold block; rw [ite_eq_left hm0]
  -- the new table, empty
  let t' : RawTable Nat Cell := { t with mask := mask, items := 0, growth := capOf mask, ctrl := fun _ ↦ ctrlEmpty }
  have hmp : mp = fun _ ↦ none := funext fun x ↦ by
    cases hx : mp x with
    | none => rfl
    | some v =>
      exfalso
      obtain ⟨_, -, j, -, hf, -⟩ := hrep.reach x v hx
      rw [hm0, Nat.and_zero] at hf
      unfold RawTable.Full at hf
      rw [hemp 0 (by decide)] at hf
      exact absurd hf (by decide)
  have hrep' : t'.Rep foldHash mp := by
    rw [hmp]
    exact RawTable.rep_fresh (t := t') hpow (.inr h3) rfl rfl fun _ _ ↦ rfl
  have hown' : ∀ p, σ'.own p → σ.own p ∨ (m0.dmem.get? p).isNone := fun p hp ↦ by
    rcases hrt'.2.2.2 p hp with h | h | ⟨_, h, _⟩
    · exact .inl h
    · exact .inr h
    · cases h
  refine .done _ ⟨h1, h2, ⟨hdf', σ', g 24, t', ?_, fun p hp ↦ (hown' p hp).imp_right .inl,
    ⟨hw0', hw8', hw16', hw24, hal, fun j hj ↦ hct' j ?_, fun j _ hf ↦ ?_⟩, hrep', hcap, ?_, ?_, ?_, ?_, ?_⟩,
    holeKept_frame hhole hsoE fun _ h ↦ .inl h.1⟩
  · rw [hold]
    refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, hpost.2.2.2.2.2⟩
    · rcases h with h | h | (h | ⟨_, h, _⟩) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl (hwr h))))
      · cases h
      · exact .inr (.inr (.inr h))
    · exact (hown' a h).imp_right .inl
  · have : j < mask + 16 := hj
    omega
  · exact absurd (show ctrlEmpty.toNat < 0x80 from hf) (by decide)
  · intro b hb
    rw [show block 40 (g 24) t'.mask = _ from hbl] at hb
    obtain rfl := List.mem_singleton.1 hb
    exact ⟨by rw [hlive]; exact List.mem_cons_self, hH'.1, hH'.2.1⟩
  · rw [show block 40 (g 24) t'.mask = _ from hbl, hold, hlive]
    exact List.Perm.refl _
  · refine .inr fun b hb ↦ ?_
    rw [show block 40 (g 24) t'.mask = _ from hbl] at hb
    obtain rfl := List.mem_singleton.1 hb
    exact ⟨hH'.1, hH'.2.1, fun i hi ↦ ⟨(hH'.2.2 i hi).1.imp_right (Or.imp_right False.elim), (hH'.2.2 i hi).2⟩⟩
  · rintro p ⟨r, hr, hin⟩ hx
    obtain rfl := List.mem_singleton.1 hr
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' hhn hin
    rcases hown' _ hx with h | h
    · exact (hhdr.2 i hi).2 (.inl h)
    · have := (hhdr.2 i hi).1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- the header, the stack and the block apart
    rw [show regions 40 (g 24) t'.mask = [(g 24 - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)),
      ctrlOff 40 (mask + 1) + mask + 1 + 16)] from by unfold regions; rw [ite_eq_right hmne, ← hbl]]
    have hst := hdisj.1 (stackRegion m0 (S + 112)) (by simp)
    have hhs := (List.pairwise_cons.1 hdisj.2).1 (stackRegion m0 (S + 112)) List.mem_cons_self
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_,
      List.pairwise_singleton _ _⟩⟩⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact hhn
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hst
      obtain rfl := List.mem_singleton.1 hr
      exact hH.2.1
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact hhs
      obtain rfl := List.mem_singleton.1 hr
      refine (apart_of_disj hhn (by show 0 < ctrlOff 40 (mask + 1) + mask + 1 + 16; omega) (by decide)
        fun i hi hx ↦ ?_).symm
      obtain ⟨j, hj, hq⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' hhn hx
      exact hne i hi (by rw [hq]; exact hhdr.2 j hj)
    · obtain rfl := List.mem_singleton.1 hr
      refine (apart_of_disj hst (by show 0 < ctrlOff 40 (mask + 1) + mask + 1 + 16; omega)
        (by show 0 < S + 112 + 8; omega) fun i hi hx ↦ ?_).symm
      exact (hH.2.2 i hi).2.2 hx

/-- **The seeds' `reserve_rehash` meets `SeedsReserveSpec`**, given `fallible_with_capacity`'s contract
with 112 bytes less of stack. -/
theorem seedsReserve (hp : Placed code k) (hfc : FallibleFor AtAllocFailure (2 ^ 34) rt S) :
    SeedsReserveSpec rt (S + 112) := by
  intro add σ ctrl t mp hm0 h0 h32 m h
  rw [show Kraken.label! seedsRehashLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine (entry_step h hm0 h0 h32 hp hfc).bind fun st hst ↦ ?_
  rcases hst with ⟨g, hA⟩ | hst
  · exact (post_step h hm0 hp hA).mono fun _ h ↦ .inl h
  · exact .done _ (.inr hst)

/-- **`SeedsReserveSpec`**, from the runtime's contracts. -/
theorem seedsReserve_spec {kc Sc : Nat} (hp : Placed code k) (hc : Placed Std.AllocGlobal.code kc)
    (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S) : SeedsReserveSpec rt (S + 112) :=
  seedsReserve hp (ProverX64V3Clmul.HashCap.fallible_alloc hc hmal hms hS)

#guard_axioms seedsReserve_spec

end

end ProverX64V3Clmul.Execute.SegRun.Args.Seeds
