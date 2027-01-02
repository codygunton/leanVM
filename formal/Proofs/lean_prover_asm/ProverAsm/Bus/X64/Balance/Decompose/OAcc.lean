module

public import ProverAsm.Bus.X64.Balance.Decompose.OAccPre
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Contract.Layout.ArgsUnique
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame

/-!
# `decompose_prove`'s owned blocks: a coordinate

`acc_call`: the call of `accumulate_form` on coordinate `i` with the weight `eq_hi · w[i]`, from `cC s` to `cAc s`: the owner's form is the model's `accumulateForm`, its products' buffer the old one or one that
took its place; or the callee's stop. `cAc_walk`, `coords_walk`: on to the next coordinate, and after the last to the blocks loop's head.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverAsm.Contract.Bus.Callees (AccumulatePre AccumulatePost accumulateFormLabel bufBlock accumulateRodata)
open ProverAsm.Bus.X64.LeafFns (AccumulateFit)
open ProverAsm.Bus.X64.Balance.CutState (vb)
open ProverAsm.Commit.X64.Absorb (eq_apply)

@[expose] public section

/-- **`accumulate_form`'s contract for the calls of a run from `s0`**, its stops `Stp`. -/
def AccTo [Host] (s0 : MachineState) (Stp : MachineState → Prop) (rt : Runtime) (Sa : Nat) : Prop :=
  ∀ σ c w base f pp cap inputs, CallTo s0 Stp (Kraken.label! accumulateFormLabel) (fun m => AccumulatePre rt Sa σ c w base f pp cap inputs m ∧ AccumulateFit (reg m .rdi) base c f)
    (fun m m' => AccumulatePost rt Sa σ c w base f pp cap m m' ∧ HoleKept m m')

/-- **A form from its contract's representation** and its headers. -/
theorem FormIn.of_bus {d : DataMem} {p : BitVec 64} {f : BusForm} {c pr : BitVec 64 × Nat} (h : BusFormAt d p f) (hc : HdrAt d p c) (hp : HdrAt d (off p 24) pr) (hz : c.2 = f.coeffs.size) : FormIn d (vb 24 c ++ vb 40 pr) p f := by
  obtain ⟨⟨q, hv⟩, ⟨q', hv', hps⟩, hk⟩ := h
  obtain ⟨rfl, hn⟩ := vec_hdr hv.1 hc
  obtain ⟨rfl, hn'⟩ := vec_hdr hv' hp
  rw [Array.length_toList] at hn
  exact ⟨⟨_, hv, (vb_in hn).mono fun _ hx => List.mem_append_left _ hx⟩, ⟨_, hv', hps, (vb_in hn').mono fun _ hx => List.mem_append_right _ hx⟩, hk, hz ▸ hc.1⟩

/-- The forms after one more coordinate. -/
theorem accO_succ {a : BalanceArgs} {s b i : Nat} (hi : i < (blkOf a s b).coords.length) {r : List E × E × List E} {cs : List ColumnClaim} :
    accO a s b (i + 1) r cs = ((accO a s b i r cs).1.modify (ownT a s b) (accumulateForm (ownC a s b) (blkOf a s b).coords[i] (eqHi a r s b * (sideW r.1 s).getD i 0)), (accO a s b i r cs).2) := by
  unfold accO
  refine Prod.ext ?_ rfl
  dsimp only
  apply Array.ext (by simp)
  intro j h1 h2
  rw [Array.getElem_modify, Array.getElem_modify]
  split
  · rename_i he; subst he; rw [Array.getElem_modify, ite_eq_left rfl, blkForm_succ hi]
  · rename_i he; rw [Array.getElem_modify, ite_eq_right he]

/-- Weaker facts of a cut. -/
theorem PSideG.mono [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs} {o : Origin} {s : Nat} {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod} {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hQ : ∀ r cs L, Q r cs L g d → Q' r cs L g d) (h : PSideG rt S σ0 m0 a o s R C W O Q g d) : PSideG rt S σ0 m0 a o s R C W O Q' g d := by
  obtain ⟨h1, h2, h3, σ, h4, h5, w, beta, zeta, sp, bytes, h6, h7, h8, fs, cs, sp', bytes', L, h9, h10, h11, h12, h13, h14, h15, hq⟩ := h
  exact ⟨h1, h2, h3, σ, h4, h5, w, beta, zeta, sp, bytes, h6, h7, h8, fs, cs, sp', bytes', L, h9, h10, h11, h12, h13, h14, h15, hQ _ _ _ hq⟩

/-- The live blocks after the products' buffer moved: those but the old one, and the new. -/
theorem live_moved {live live' : List (BitVec 64 × Nat)} {p p' : BitVec 64} {n n' : Nat} (h : live'.Perm (bufBlock p' 40 n' ++ (bufBlock p 40 n).foldl List.erase live)) :
    (∀ x ∈ live, x ∉ bufBlock p 40 n → x ∈ live') ∧ (∀ x ∈ live', x ∈ bufBlock p' 40 n' ∨ x ∈ live) ∧
      (live'.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) → ∀ x ∈ bufBlock p' 40 n', 0 < x.2 → ∀ y ∈ live, y ∉ bufBlock p 40 n → y ≠ x) := by
  have he : ∀ x ∈ live, x ∉ bufBlock p 40 n → x ∈ (bufBlock p 40 n).foldl List.erase live := fun x hx hn => by
    unfold bufBlock at hn ⊢
    split
    · exact hx
    · rename_i h0
      rw [ite_eq_right h0, List.mem_singleton] at hn
      exact (List.mem_erase_of_ne hn).mpr hx
  refine ⟨fun x hx hn => h.mem_iff.mpr (List.mem_append_right _ (he x hx hn)), fun x hx => (List.mem_append.mp (h.mem_iff.mp hx)).imp_right fun hx => ?_, fun hpw x hx hpos y hy hn hxy => ?_⟩
  · unfold bufBlock at hx
    split at hx
    · exact hx
    · exact List.mem_of_mem_erase hx
  · subst hxy
    have := (List.pairwise_append.mp ((h.pairwise_iff fun h => Or.symm h).mp hpw)).2.2 y hx y (he y hy hn)
    omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- The weight's bytes written. -/
theorem wgt_bytes {env : Env} {ws : List Write} {v : Sym} {b' : BitVec 64} (hw : ws = [⟨0, 0, 8, v⟩, ⟨0, 296, 8, wgtE 2⟩, ⟨0, 288, 8, wgtE 1⟩, ⟨0, 280, 8, wgtE 0⟩]) {l t : Nat} (hl : l < 3) (ht : t < 8) :
    memByte env ws 0 b' (280 + (8 * l + t)) = some (Sym.byteOf ((wgtE l).eval env) t) := by
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  subst hw
  rcases hl' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The form's blocks after `accumulate_form`**: what `form_open` asks of a step, from the contract. -/
theorem acc_moved (h : BalanceInputs rt S σ0 a m0) {σ : RtState} {d1 d2 : MachineData} {W : List (BitVec 64 × Nat)} {p : BitVec 64} {t base : Nat} {c pr : BitVec 64 × Nat} {f : BusForm} {co : ProverAsm.Model.Bus.Balance.Coord} {w : E}
    (hSr : Sa + 80 * ProverAsm.Contract.Bus.Callees.coordHeight co + fsz ≤ S) (hrsp1 : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hB : Blocks (widen a σ0) m0 σ d1 W) (hXB : ∀ x ∈ formX p c pr, x ∈ W)
    (hpw : (formX p c pr).Pairwise fun x y => Apart x.1 x.2 y.1 y.2) (ht : t < 6) (hc : HdrAt d1.dmem (off p (72 * t)) c) (hform : FormIn d1.dmem (vb 24 c ++ vb 40 pr) (off p (72 * t)) f) (hrcx : reg d1 .rcx = off p (72 * t))
    (hpost : AccumulatePost rt Sa σ co w base f pr.1 pr.2 d1 d2) :
    ∃ σ' pp' cap' G, RtPostGive rt (Sa + 80 * ProverAsm.Contract.Bus.Callees.coordHeight co) σ σ' G (InBlk (formX p c pr)) d1 d2 ∧ d2.df = false ∧ (∀ q, G q → InBlk (formX p c pr) q) ∧ Moves rt S m0 σ σ' (InBlk (formX p c pr)) d1 d2 ∧
      (∀ x ∈ σ.live, x ∉ formX p c pr → x ∈ σ'.live) ∧ (∀ x ∈ (p, 432) :: vb 24 c, x ∈ σ'.live) ∧
      (∀ x ∈ σ'.live, x ∈ σ.live ∨ ∀ i < x.2, σ.own (x.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone ∨ InBlk (formX p c pr) (x.1 + BitVec.ofNat 64 i)) ∧
      (∀ x ∈ vb 40 (pp', cap'), (0 < x.2 ∧ x ∈ σ'.live ∧ ∀ i < x.2, σ.own (x.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone ∨ InBlk (formX p c pr) (x.1 + BitVec.ofNat 64 i)) ∧ ∀ y ∈ σ.live, y ∉ vb 40 pr → y ≠ x) ∧
      (∀ i < 432, ¬(72 * t ≤ i ∧ i < 72 * t + 72) → d2.dmem.get? (p + BitVec.ofNat 64 i) = d1.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      HdrAt d2.dmem (off p (72 * t)) c ∧ HdrAt d2.dmem (off p (72 * t + 24)) (pp', cap') ∧ FormIn d2.dmem (vb 24 c ++ vb 40 (pp', cap')) (off p (72 * t)) (accumulateForm base co w f) := by
  obtain ⟨σ', pp', cap', hpost, hdf2, hperm, hBL, hmvd, -, hbus, h24, hp32, hp24, -, -⟩ := hpost
  set X := formX p c pr with hX
  have hcz : c.2 = f.coeffs.size := ProverAsm.Contract.Layout.usize_unique hc.1 hform.2.2.2
  have hwo : BitVec.ofNat 64 (Runtime.wordOf d1.dmem (off (off p (72 * t)) 8) 8) = c.1 := by
    rw [(LayoutTables.Pair.wordAt_of_usizeAt hc.2).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hrcx] at hbus h24 hp32 hp24
  have hvc : ∀ x ∈ vb 24 c, x ∈ X := fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hvp : ∀ x ∈ vb 40 pr, x ∈ X := fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hbm : (p, 432) ∈ X := List.mem_cons_self
  have hbn := hB.nw _ (hXB _ hbm)
  have hbn' := hbn
  unfold NoWrap at hbn'
  dsimp only at hbn'
  have hregX : ∀ {q}, InRegions (vb 40 pr) q → InBlk X q := fun ⟨x, hx, hr⟩ => inBlk_of_inRegions (fun y hy => hB.nw y (hXB y hy)) ⟨x, hvp x hx, hr⟩
  have hcX : ∀ {q}, InRange c.1 (24 * f.coeffs.size) q → c.2 ≠ 0 ∧ InRegions (vb 24 c) q := fun {q} hr => by
    rw [← hcz] at hr
    have h0 : c.2 ≠ 0 := fun h0 => by rw [h0] at hr; obtain ⟨j, hj, -⟩ := range_byte hr; omega
    exact ⟨h0, (c.1, 24 * c.2), by unfold vb; rw [ite_eq_right h0]; exact List.mem_singleton_self _, hr⟩
  have hfX : ∀ {q}, InRange (off p (72 * t)) 72 q → InBlk X q := fun hr => by
    obtain ⟨j, hj, rfl⟩ := range_byte hr
    rw [off, off_off]
    exact inBlk_of hbm hbn (by show _ < 432; omega)
  have hGX : ∀ q, (InRange (reg d1 .rcx) 72 q ∨ InRegions (bufBlock pr.1 40 pr.2) q ∨ InRange (BitVec.ofNat 64 (Runtime.wordOf d1.dmem (off (reg d1 .rcx) 8) 8)) (24 * f.coeffs.size) q) → InBlk X q := fun q hq => by
    rw [hrcx, hwo] at hq
    rcases hq with hq | hq | hq
    · exact hfX hq
    · exact hregX hq
    · obtain ⟨x, hx, hr⟩ := (hcX hq).2
      exact inBlk_of_inRegions (fun y hy => hB.nw y (hXB y hy)) ⟨x, hvc x hx, hr⟩
  have hpost' := give_mono hpost (Gr' := InBlk X) fun q hq => hregX hq
  have hmv : Moves rt S m0 σ σ' (InBlk X) d1 d2 := .of_post h hSr hrsp1 hpost' (fun p hp => .inr (hGX p hp)) fun p hp _ => hGX p hp
  obtain ⟨lm1, lm2, lm3⟩ := live_moved hperm
  have hnd : X.Nodup := nodup_of_apart hpw fun x hx => (hB.2 x (hXB x hx)).1
  have hndp : ∀ x ∈ (p, 432) :: vb 24 c, x ∉ vb 40 pr := fun x hx hx' => by
    have := (List.nodup_append.mp (show (((p, 432) :: vb 24 c) ++ vb 40 pr).Nodup from hnd)).2.2 x hx x hx'
    exact this rfl
  have hsrcX : ∀ x ∈ X, ∀ j < x.2, InBlk X (x.1 + BitVec.ofNat 64 j) := fun x hx j hj => inBlk_of hx (hB.nw _ (hXB x hx)) hj
  have hnewsrc : ∀ x ∈ bufBlock pp' 40 cap', x ∈ vb 40 pr ∨ ∀ j < x.2, σ.own (x.1 + BitVec.ofNat 64 j) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 j)).isNone ∨ InBlk X (x.1 + BitVec.ofNat 64 j) := fun x hx => by
    rcases hmvd with he | hH
    · rw [he] at hx; exact .inl hx
    · exact .inr fun j hj => ((hH x hx).2.2 j hj).1.imp_right fun h => h.imp_right fun h => hregX h
  have hc' : HdrAt d2.dmem (off p (72 * t)) c := by
    have hpn : (off p (72 * t)).toNat = p.toNat + 72 * t := toNat_off (by omega)
    have := HdrAt.keep (L := [(off p (72 * t), 24)]) (d := d1.dmem) (d' := d2.dmem) (fun y hy => by rw [List.mem_singleton] at hy; subst hy; unfold NoWrap; dsimp only; omega) (fun q ⟨y, hy, h1, h2⟩ => by
      rw [List.mem_singleton] at hy
      subst hy
      obtain ⟨j, hj, rfl⟩ := addr_of_range h1 h2
      exact h24 j hj) (.inr ⟨_, List.mem_singleton_self _, le_rfl, le_rfl⟩) (n := 24) (o := 0) (by decide) (b := c) (by rw [off_off']; exact hc)
    rwa [off_off'] at this
  have hpr' : HdrAt d2.dmem (off p (72 * t + 24)) (pp', cap') := by
    refine ⟨by rw [← off_off']; exact hp24, ?_⟩
    rw [off_off', show 72 * t + 24 + 8 = 72 * t + 32 by omega, ← off_off']
    exact hp32
  refine ⟨σ', pp', cap', _, hpost', hdf2, hGX, hmv, fun x hx hnX => lm1 x hx fun h => hnX (hvp x h), fun x hx => lm1 x (hB.2 x (hXB x ?_)).2.2 (hndp x hx), fun x hx => (lm2 x hx).elim (fun hx => (hnewsrc x hx).imp_left fun hx => (hB.2 x (hXB x (hvp x hx))).2.2) .inl,
    fun x hx => ?_, fun j hj hn => ?_, hc', hpr', FormIn.of_bus hbus hc' (by rw [off_off']; exact hpr') (by rw [accumulateForm_size]; exact hcz)⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hbm
    · exact hvc x hx
  · have hxb : x ∈ bufBlock pp' 40 cap' := hx
    have hpos : 0 < x.2 := by
      unfold bufBlock at hxb
      split at hxb
      · cases hxb
      · rw [List.mem_singleton] at hxb; subst hxb; dsimp only; omega
    exact ⟨⟨hpos, (hBL x hxb).1, (hnewsrc x hxb).elim (fun hx j hj => .inr (.inr (hsrcX x (hvp x hx) j hj))) id⟩, lm3 hpost.2.2.1.2.1 x hxb hpos⟩
  · have hqB := hB.2 _ (hXB _ hbm)
    obtain ⟨hs1, hs2⟩ := hqB.2.1.2.2 j hj
    have hen : (p + BitVec.ofNat 64 j).toNat = p.toNat + j := toNat_off (a := p) (k := j) (by omega)
    have hpn : (off p (72 * t)).toNat = p.toNat + 72 * t := toNat_off (by omega)
    have hoth : ∀ y ∈ vb 24 c ++ vb 40 pr, ¬InRange y.1 y.2 (p + BitVec.ofNat 64 j) := fun y hy hr => by
      have hyX : y ∈ X := List.mem_cons_of_mem _ hy
      have hap := (List.pairwise_cons.mp hpw).1 y hy
      have hyn := hB.nw y (hXB y hyX)
      rw [inRange_iff hyn, hen] at hr
      unfold Apart at hap
      dsimp only at hap
      omega
    refine hpost.2.2.2.1 _ fun hc => ?_
    rcases hc with hc | hc | hc | hc
    · exact hs2 hc
    · exact stack_srcW h (scratch_byte h hSr hrsp1 hc).2 hs1
    · rw [hrcx, hwo] at hc
      rcases hc with hc | ⟨y, hy, hr⟩ | hc
      · rw [inRange_iff (by omega), hen, hpn] at hc; omega
      · exact hoth y (List.mem_append_right _ hy) hr
      · obtain ⟨-, y, hy, hr⟩ := hcX hc
        exact hoth y (List.mem_append_left _ hy) hr
    · have := hqB.2.1.1 j hj
      rw [Option.isNone_iff_eq_none.mp hc] at this; cases this

/-- **`accumulate_form` on coordinate `i`** (5217). -/
theorem acc_call (h : BalanceInputs rt S σ0 a m0) (hSa : Sa + 80 + fsz ≤ S) (hj : JumpOk S σ0 a m0) {s0 : MachineState} {Stp : MachineState → Prop} (hac : AccTo s0 Stp rt Sa) {s b i : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hr0 : Reaches s0 st) (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) {lf : Leaf} (hok : leafOk (cC s) (.callTo (cbAf s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cC s).envAt k g st.data) k st1) (hr1 : Reaches st st1) (hstop : lf.stop = .call accFormSym 5218) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cAc s) (PAc rt S σ0 m0 a o s b i) g' st2 (rtRel (widen a σ0).own)) ∨ Stp st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hfz : fsz = 2464 := rfl
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hσ := leafOk_call_sigma (c := cbAf s) rfl hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 296, 8, wgtE 2⟩, ⟨0, 288, 8, wgtE 1⟩, ⟨0, 280, 8, wgtE 0⟩] := leafOk_call_ws (c := cbAf s) rfl hok
  have hm := hl.1
  have h0 : (cC s).rs[0]? = some (17, fsz + 72) := rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hwO : writesWithin lf.S limO = true := by unfold writesWithin; rw [hws]; decide
  have hso := hm.sameOutside_within hA.wf hwO
  have hP1 : PC rt S σ0 m0 a o s b i g st1.data :=
    psideO_leaf h hS (by omega) hA hb0 hA.p hm hwO (fun _ _ => rfl) rfl fun σ r cs L hDS hB hLk ⟨⟨⟨hq, h102⟩, hco⟩, hr⟩ => by
      have hJL : ∀ x ∈ jobsW g ++ L, x ∈ oW a s b g ++ L := fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx
      exact ⟨⟨⟨hq.keep hs (fun _ _ => rfl) rfl rfl rfl rfl (fun x hx => hB.nw x (hJL x hx)) fun q hq => hLk q (InBlk.mono hJL hq), h102⟩, hco⟩, hr⟩
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  have hown : (sideOwners a s).getD b none = some (ownT a s b, ownC a s b) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨⟨-, hown, -⟩, -⟩, -⟩, -⟩ := id hPI
    exact hown
  have ht := own_lt h.bounded hs hown
  rw [show tableSpans.length = 6 from rfl] at ht
  obtain ⟨r, cs, L, c, pr, f, ⟨⟨⟨hq, h102⟩, hco⟩, hcp, h110, h111⟩, hDS, hrt, hB, hWf, hXL, hpw, hf, hc, hpr, hform, hgo⟩ := form_open h hs ht hPI hin1 hag1 fun _ _ _ hq => hq.1.1.1.1
  have hi := hcp.1
  have hi16 : i < 16 := by have := own_len h.bounded hs hown; omega
  obtain ⟨hwl, hwn, hwb, -⟩ := w_new hDS hs hi16
  have hst : ∀ q, ¬scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hso q fun hl => hq (limO_stack h hS hb0 hl)
  -- the weight
  have e8 : ((cC s).regions g)[8]? = some (g 110, 24) := by rw [Cut.regions_get]; rfl
  have b8 : ((cC s).envAt k g st.data).base 8 = g 110 := Env.base_eq e8
  have hwb' : BytesAt st.data.dmem (g 110) ((sideW r.1 s).getD i 0).toBytes := fun t ht => by
    rw [h110, ← hst _ (new_ok h hwn (by rwa [E_toBytes_length] at ht)).2]; exact hwb t ht
  have hld : ∀ l < 3, ((cC s).envAt k g st.data).load 8 (8 * l) 8 = lw ((sideW r.1 s).getD i 0) l := fun l hl => by
    have hu := lw_of_bytes (by rw [h110]; exact hwn.2.1) hwb' hl
    exact (load8 b8 hu).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  obtain ⟨⟨e114, e115, e116, e117, e118, e119⟩, e120⟩ := hco
  have hlim : LimbsOk ((cC s).envAt k g st.data) (.var 114) (.var 115) (.var 118) (.var 119) (.var 117) (.var 116) (.load 8 0 8) (.load 8 8 8) (.load 8 16 8) (eqHi a r s b) ((sideW r.1 s).getD i 0) :=
    ⟨e114, e115, e118, e119, e117, e116, hld 0 (by decide), hld 1 (by decide), hld 2 (by decide)⟩
  have harg : ∀ {x : Reg64} {v : Sym}, (x, v) ∈ (cbAf s).args → reg st1.data x = v.eval ((cC s).envAt k g st.data) := fun hr => hm.regs _ _ (leafOk_call_arg hok hr)
  have hrdi : reg st1.data .rdi = g 112 := (harg (v := .var 112) (by simp [cbAf])).trans rfl
  have hrsi : reg st1.data .rsi = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 280 := by
    rw [harg (v := .ptr 0 280) (by simp [cbAf])]
    show ((cC s).envAt k g st.data).base 0 + BitVec.ofInt 64 280 = _
    rw [Env.base_eq hb0]; rfl
  have hrdx : reg st1.data .rdx = g 99 := (harg (v := .var 99) (by simp [cbAf])).trans rfl
  have hrcx : reg st1.data .rcx = off (g (78 + s)) (72 * ownT a s b) := ((harg (v := .var 120) (by simp [cbAf])).trans rfl).trans e120
  have hwt : BytesAt st1.data.dmem (reg st1.data .rsi) (eqHi a r s b * ((sideW r.1 s).getD i 0)).toBytes := by
    obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
    have hlf := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
    rw [hrsi]
    refine bytes_of_lw (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun l hl t ht => ?_
    have hr := hm.mem 0 _ _ hb0 (280 + (8 * l + t)) (by omega)
    have he : (wgtE l).eval ((cC s).envAt k g st.data) = lw (eqHi a r s b * ((sideW r.1 s).getD i 0)) l := eval_limbE (tab7_ok h hS hA) hlim hl
    rw [wgt_bytes hws hl ht, he] at hr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hr
  have hro : ∀ t ∈ accumulateRodata, ∀ j < t.2, st1.data.dmem.get? (t.1 + BitVec.ofNat 64 j) = m0.dmem.get? (t.1 + BitVec.ofNat 64 j) := fun t ht => by
    obtain ⟨-, h1, h2, -, h4, h5⟩ := acc_tabs h hj t ht
    exact ro_leaf h hS hA (ext := [(140, 16), (110, 24)]) rfl rfl bCut_dirty (fun q hq => hso q fun hl => hq (.inl (limO_stack h hS hb0 hl))) h1 h2 h4 h5
  have hk01 := hPI.2.1
  have hpre := acc_pre h hSa hj hs hrsp1 hk01.mem hrt hdf1 hin1 hq hi hB hXL hpw hf hc hpr hform hcp hrdi hrsi hrdx hrcx hwt hro
  have hht := (own_fit h.built hs hown _ (List.getElem_mem hi)).2.1
  have hSr : Sa + 80 * ProverAsm.Contract.Bus.Callees.coordHeight (blkOf a s b).coords[i] + fsz ≤ S := by omega
  have he : callEntry ((cC s).envAt k g st.data) lf.stop = some (Kraken.Labels.label! accumulateFormLabel) := by rw [hstop]; rfl
  have hXB : ∀ x ∈ (formX (g (78 + s)) c pr), x ∈ oW a s b g ++ claimsW g ++ L := fun x hx => List.mem_append_right _ (hXL x hx)
  have hz : ∀ m, m = st1.data → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (AccumulatePost rt Sa σ (blkOf a s b).coords[i] (eqHi a r s b * ((sideW r.1 s).getD i 0)) (ownC a s b) f pr.1 pr.2 m st.data ∧ HoleKept m st.data)) ∨ Stp st) ⟨m, Kraken.Labels.label! accumulateFormLabel⟩ :=
    (hac σ _ _ _ f pr.1 pr.2 a.inputs).at hok hl he hpre (hr0.trans hr1)
  refine (Balance.At2.callStep (Stp := Stp) hA hok hl he (Pc := fun m => m = st1.data) (Qc := fun m m' => AccumulatePost rt Sa σ (blkOf a s b).coords[i] (eqHi a r s b * ((sideW r.1 s).getD i 0)) (ownC a s b) f pr.1 pr.2 m m' ∧ HoleKept m m') hz rfl
    (Rc := fun q => σ.own q ∨ scratch st1.data (Sa + 80 * ProverAsm.Contract.Bus.Callees.coordHeight (blkOf a s b).coords[i]) q ∨ InBlk (formX (g (78 + s)) c pr) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PAc rt S σ0 m0 a o s b i) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  obtain ⟨hpost, hh⟩ := hq2
  obtain ⟨σ', pp', cap', G, hpost', hdf2, hGX, hmv, q1, q2, q3, q4, q5, q6, q7, q8⟩ := acc_moved h hSr hrsp1 hB hXB hpw ht hc hform hrcx hpost
  have hr8 : ∀ r b' n, 8 ≤ r → ((cC s).regions g)[r]? = some (b', n) → b' = off (g (59 + 7 * s)) (24 * i) ∧ n = 24 := fun r b' n hr hb => by
    obtain ⟨h1, h2⟩ := (bCut_reg8 (s := s) (i := 5161) (blk := .var 85) (j := 110) (n := 24)).2 r b' n hr hb
    exact ⟨h1.trans h110, h2⟩
  have hwX : ∀ t < 24, ¬InBlk (formX (g (78 + s)) c pr) (off (g (59 + 7 * s)) (24 * i) + BitVec.ofNat 64 t) := fun t ht hx => by
    refine hWf.1 (g (59 + 7 * s), 24 * (sideW r.1 s).length) (sideRegs_mem hs _ (by simp [sideRegs])) (24 * i + t) (by rw [hwl]; show _ < 24 * 16; omega) ?_
    rw [← off_off]
    exact InBlk.mono hXB hx
  have hregs := regs_ok h hS (B := cC s) (ext := [(110, 24)]) rfl rfl (by simp [cC, bCut]) hA (bCut_nib hA) hrt fun r b' n hr hb t ht => by
    obtain ⟨rfl, rfl⟩ := hr8 r b' n hr hb
    exact new_ok h hwn ht
  have hcall := rt_call_eff_mixW (B := cAc s) (g' := (cbAf s).ghosts (cC s) lf.S ((cC s).envAt k g st.data) st2.data)
    (p := 8) h hSr hA h0 hrsp1 hk1 hrt hpost' (Gx := InBlk (formX (g (78 + s)) c pr)) (clim := []) (fun q hq => .inr (hGX q hq))
    (fun q hq => (blk_byte hB (InBlk.mono hXB hq)).1) (fun _ h => h)
    (fun r b' n hr t ht hx => by
      rcases Nat.lt_or_ge r 8 with h7 | h7
      · exact low_src h hS (B := cC s) (ext := [(110, 24)]) rfl rfl (by simp [cC, bCut]) hA (bCut_nib hA) h7 hr t ht (blk_byte hB (InBlk.mono hXB hx)).1
      · obtain ⟨rfl, rfl⟩ := hr8 r b' n h7 hr
        exact hwX t ht hx) hregs
  have gv : (cbAf s).ghosts (cC s) lf.S ((cC s).envAt k g st.data) st2.data = gOf [(121, .ptr 8 16), (111, adS (.var 111) (.lit 1))] ((cC s).envAt k g st.data) := funext fun j => by
    show gC (sigmaOf (cC s) (cbAf s).B lf.S (exOf (cbAf s).res (cbAf s).resM)) (cbAf s).res (cbAf s).resM _ _ j = _
    rw [hσ]
    rfl
  obtain ⟨g', hg'⟩ : ∃ x, x = gOf [(121, .ptr 8 16), (111, adS (.var 111) (.lit 1))] ((cC s).envAt k g st.data) := ⟨_, rfl⟩
  rw [gv, ← hg'] at hcall ⊢
  have gne : ∀ j, j ≠ 121 → j ≠ 111 → g' j = g j := fun j h1 h2 => by rw [hg']; exact gOf_ne (by simp [h1, h2])
  have g121 : g' 121 = off (g (59 + 7 * s)) (24 * i + 16) := by
    rw [hg']
    show ((cC s).envAt k g st.data).base 8 + BitVec.ofInt 64 16 = _
    rw [b8, h110, off, off, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, off_off]
  have g111 : g' 111 = BitVec.ofNat 64 i := by
    rw [hg']
    show BinOp.apply .add .W64 (g 111) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact h111
  have hab := bCut_ab h hS (B := cAc s) (extra := []) (al := []) (g' := g') (k := k) (d := st2.data) rfl rfl rfl ((gne 17 (by decide) (by decide)).trans (base17 hA)) ((gne 140 (by decide) (by decide)).trans (bCut_nib hA)) (fun _ hq => nomatch hq)
  refine ⟨hcall, fun q hq => by simp [cbAf] at hq, fresh2_none (by show ((cD s).rs ++ [(140, 16)]).length ≤ 8; rw [List.length_append, show (cD s).rs = c0.rs from rfl, c0_rs]; decide), hab.1, hab.2, ?_⟩
  refine hgo σ' st2.data (pp', cap') (accumulateForm (ownC a s b) (blkOf a s b).coords[i] (eqHi a r s b * ((sideW r.1 s).getD i 0))) g' (accO a s b (i + 1)) _ hmv hh hdf2 q1 q2 q3 q4 q5 q6 q7 q8 (fun j hj => gne j (by omega) (by omega)) (gne 100 (by decide) (by decide)) (accO_succ hi) fun L' hbf =>
      ⟨⟨⟨⟨hbf, hown, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ⟨hi, ?_, ?_⟩, ?_, g111⟩
  · rw [gne 98 (by decide) (by decide)]; exact hq.2.2.1
  · rw [gne 93 (by decide) (by decide)]; exact hq.2.2.2.1
  · rw [gne 99 (by decide) (by decide)]; exact hq.2.2.2.2.1
  · rw [gne 101 (by decide) (by decide)]; exact hq.2.2.2.2.2
  · rw [gne 102 (by decide) (by decide)]; exact h102
  · simp only [gne 114 (by decide) (by decide), gne 115 (by decide) (by decide), gne 116 (by decide) (by decide), gne 117 (by decide) (by decide), gne 118 (by decide) (by decide), gne 119 (by decide) (by decide)]
    exact ⟨e114, e115, e116, e117, e118, e119⟩
  · rw [gne 120 (by decide) (by decide), gne (78 + s) (by omega) (by omega)]; exact e120
  · rw [gne 112 (by decide) (by decide)]; exact hcp.2.1
  · rw [gne 113 (by decide) (by decide)]; exact hcp.2.2
  · rw [g121, gne (59 + 7 * s) (by omega) (by omega)]

end

end

end ProverAsm.Bus.X64.Balance.Decompose
