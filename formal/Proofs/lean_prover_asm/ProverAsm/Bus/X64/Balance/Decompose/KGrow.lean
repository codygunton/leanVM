module

public import ProverAsm.Bus.X64.Balance.Decompose.KNew
public import ProverAsm.Bus.X64.Balance.Decompose.WalkGrow
public import ProverAsm.Bus.X64.Balance.Decompose.KCall
public import ProverAsm.Bus.X64.Balance.Decompose.Ends
public import ProverAsm.Bus.X64.Balance.Decompose.JobsBound
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Bus.X64.Balance.Forms.State
import ProverAsm.Bus.X64.Balance.Decompose.Owned
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Commit.X64.Absorb.Div
import Elf.X64.Sym.Cfg.RtPost

/-!
# `prove_balance`'s coordinates loop: the jobs grown

At the jobs' scan's end with the jobs full (length their capacity), the code calls `RawVec<(usize, usize)>::grow_one`
on the jobs' `Vec` (5020). The call regrows the jobs' block `W g` into a new one at the new buffer and capacity, which
replaces it among the live blocks; every other block, the data `DecStatic` reads, the transcript and the blocks `L`
keep their bytes and stay live (`PSide.grow`): their bytes are none of `W g`'s, so none of the call's gift.
`cG_grow`: the call from `cJh s`'s walk, `PJh s b i j` at the jobs' end to `PN s b i` at `cG s`, or a stop.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Statement.RawVec ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.TranscriptTier (VecHdr Disjoint NotOwned BlocksLive Moved stackRegion)
open ProverAsm.Commit.X64.Absorb (eq_apply)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- The jobs' block is not empty. -/
theorem jobsW_pos {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (hx : x ∈ jobsW g) : 0 < x.2 := by
  by_cases h0 : g 84 = 0
  · simp [jobsW, h0] at hx
  · simp only [jobsW, h0, ↓reduceIte, List.mem_singleton] at hx
    subst hx
    have : (g 84).toNat ≠ 0 := fun he => h0 (BitVec.eq_of_toNat_eq he)
    simp only
    omega

/-- A block of the jobs' blocks holds its own base. -/
theorem jobsW_base {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (hx : x ∈ jobsW g) : InBlk (jobsW g) x.1 :=
  ⟨x, hx, le_rfl, Nat.lt_add_of_pos_right (jobsW_pos hx)⟩

/-- Erasing leaves a sublist. -/
theorem foldl_erase_sublist {α : Type} [BEq α] : ∀ (l L : List α), (l.foldl List.erase L).Sublist L
  | [], _ => List.Sublist.refl _
  | x :: l, L => (foldl_erase_sublist l (L.erase x)).trans (List.erase_sublist)

/-- A range no longer among the ones erased stays. -/
theorem mem_foldl_erase {x : BitVec 64 × Nat} : ∀ {l L : List (BitVec 64 × Nat)}, x ∉ l → x ∈ L →
    x ∈ l.foldl List.erase L
  | [], _, _, hL => hL
  | y :: l, L, hx, hL => by
    rw [List.foldl_cons]
    exact mem_foldl_erase (fun h => hx (List.mem_cons_of_mem _ h))
      ((List.mem_erase_of_ne fun he => hx (by rw [he]; exact List.mem_cons_self)).mpr hL)

/-- A byte of the regions `L` that do not wrap is a byte of their blocks. -/
theorem inBlk_of_inRegions {L : List (BitVec 64 × Nat)} (hnw : ∀ x ∈ L, NoWrap x.1 x.2) {p : BitVec 64}
    (h : ProverAsm.Statement.TranscriptTier.InRegions L p) : InBlk L p :=
  let ⟨x, hx, hr⟩ := h
  ⟨x, hx, (inRange_iff (hnw x hx)).mp hr⟩

/-- **The pairs moved**: the bytes of the pairs `ys` at `b` now at `b'`. -/
theorem pairsAt_move {d d' : DataMem} {b b' : BitVec 64} {ys : List (Nat × Nat)} (h : PairsAt d b ys)
    (hby : BytesAt d' b' (NativeRustcX64.bytesOf d b (16 * ys.length))) :
    PairsAt d' b' ys := fun j hj => by
  obtain ⟨h1, h2⟩ := h j hj
  exact ⟨UsizeAt.of_bytesOf hby (by omega) h1, UsizeAt.of_bytesOf hby (by omega) h2⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData}

/-- **A byte of the frame** below the return address and its 8 bytes is on the entry's stack. -/
theorem frame_scr (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- **A byte of a region of a cut of the blocks loop with no regions of its own** (`cJh s`, `cH s`): data memory at the
entry and none of the runtime's then; off the entry's stack but the frame's (region 0). -/
theorem cut_bytes0 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2}
    (hBrs : B.rs = c0.rs ++ [(140, 16)]) (hlab : B.labels = c0.labels)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H B P g st (rtRel (widen a σ0).own)) (h140 : g 140 = nibAt)
    {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.envAt k g d).regions[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) ∧
      (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · rcases c0_reg h hA hBrs hlab h7 hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, he⟩
    · intro i hi
      obtain ⟨hm, hn, -⟩ := frame_entry h.toBalanceEntry hS hi
      exact ⟨hm, hn, .inl rfl⟩
    · exact fun i hi => ⟨(he i hi).1, (he i hi).2.1, .inr (he i hi).2.2⟩
  have h7' : r = 7 := Classical.byContradiction fun hne => by
    rw [Cut.regions_get, List.getElem?_eq_none (by
      rw [hBrs, c0_rs]; simp; omega)] at hb'
    cases hb'
  subst h7'
  rw [Cut.regions_get, show B.rs[7]? = some (140, 16) by rw [hBrs, c0_rs]; rfl, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [h140]
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, hmap, hnw, -, hfr, -, hout⟩ := nib_facts h hS
  refine fun i hi => ⟨hmap i hi, fun ho => hout i hi (.inl ho), .inr fun hsc => ?_⟩
  have hni : ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) (nibAt + BitVec.ofNat 64 i) :=
    fun hr => hout i hi (.inr (.inl hr))
  unfold scratchRet at hsc
  unfold NoWrap at hnw
  unfold Apart at hfr
  rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by omega)] at hsc
  rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by omega)] at hni
  rw [hlf] at hfr
  omega

/-- **A byte of a region of a cut of the blocks loop with no regions of its own and none born**: `cut_bytes0`, none
of the entry's proof block either, so not where the blocks come from. -/
theorem cut_bytes (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2}
    (hBrs : B.rs = c0.rs ++ [(140, 16)]) (hlab : B.labels = c0.labels) (hborn : B.born = [])
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H B P g st (rtRel (widen a σ0).own)) (h140 : g 140 = nibAt)
    {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.envAt k g d).regions[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬(widen a σ0).own (b + BitVec.ofNat 64 i) ∧
      (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := fun i hi =>
  have h0 := cut_bytes0 h hS hBrs hlab hA h140 hb i hi
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  ⟨h0.1, fun ho => ho.elim h0.2.1 fun hp =>
    hA.outer r b n hb' (by rw [hborn]; simp) i hi (pb_out h hS hp), h0.2.2⟩

/-- **`grow_one` on the full jobs** (5020): from `cJh s` at the jobs' scan's end, the jobs' length their capacity,
after the call at `cG s` with the jobs' new buffer and capacity (ghosts 82, 84, the words at `744`, `752`), or a stop;
`PJh s b i j` to `PN s b i`. -/
theorem cG_grow (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {s0 : MachineState} {Stp : MachineState → Prop}
    (hgo : ∀ σ h', CallTo s0 Stp (Kraken.label! pairGrowOneLabel) (fun m => GrowOnePreFor 16 rt Sr σ h' m ∧ ProverX64V3Clmul.Runtime.GrowFits 16 h') (GrowOnePostFor 16 8 rt Sr σ h'))
    {s b i j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a o s b i j) g st (rtRel (widen a σ0).own))
    {lf : Leaf} (hok : leafOk (cJh s) (.callTo (cbG s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cJh s).envAt k g st.data) k st1) (hstop : lf.stop = .call pairGrowOneLabel 5021)
    (hr : Reaches s0 st1) (h122 : g 122 = 0) (h84 : g 83 = g 84) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cG s)
      (PN rt S σ0 m0 a o s b i) g' st2 (rtRel (widen a σ0).own)) ∨ Stp st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩] := leafOk_call_ws (c := cbG s) rfl hok
  have hσ := leafOk_call_sigma (c := cbG s) rfl hok
  have hm := hl.1
  have h0 : (cJh s).rs[0]? = some (17, fsz + 72) := rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  have hfr : ∀ o, o < fsz + 72 → (fb + BitVec.ofNat 64 o).toNat = fb.toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by rw [hlf]; omega)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- the side's facts after the leaf, which writes only the return address
  have hwO : writesWithin lf.S limO = true := by unfold writesWithin; rw [hws]; decide
  have hP1 : PJh rt S σ0 m0 a o s b i j g st1.data :=
    psideO_leaf h hS (by omega) hA hb0 hA.p hm hwO (fun _ _ => rfl) rfl fun _ _ _ _ _ hB hLk hq =>
      ⟨⟨⟨blkFacts_keep hs (fun _ _ => rfl) hB.nw hLk hq.1.1.1, hq.1.1.2⟩, hq.1.2⟩, hq.2⟩
  have h63 : 16 * (g 84).toNat < 2 ^ 63 := by
    by_cases h0' : g 84 = 0
    · rw [h0']; decide
    · exact (PSide.jobs_new hP1 h0').1
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  obtain ⟨hrt1, hk01, -, -, -, -, -, -, -, -, -, -, -, -, L1, -, -, -, hB1, -⟩ := id hPI
  have hWnw : ∀ x ∈ jobsW g, NoWrap x.1 x.2 := fun x hx => hB1.nw x (List.mem_append_left _ (List.mem_append_left _ hx))
  -- the jobs' `RawVecInner` in the frame, at `744`
  have hnone : ∀ o, 8 ≤ o → ∀ t < 8, findWrite 0 (o + t) lf.S.mem = none := fun o ho t ht => by
    rw [hws]
    simp only [findWrite]
    split
    · rename_i hc
      omega
    · rfl
  have hcapU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 744) (g 84).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 744) (v := .var 84) (by simp [cJh, bCut, blockVarW, slotW]) hb0
      (by omega) (hnone 744 (by omega))
  have hptrU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 752) (g 82).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 752) (v := .var 82) (by simp [cJh, bCut, blockVarW, slotW]) hb0
      (by omega) (hnone 752 (by omega))
  have hrdi : reg st1.data .rdi = fb + BitVec.ofNat 64 744 := by
    have e : reg st1.data .rdi = (Sym.ptr 0 744).eval ((cJh s).envAt k g st.data) :=
      hm.regs .rdi _ (leafOk_call_arg hok (c := cbG s) (by simp [cbG]))
    rw [e]
    show ((cJh s).envAt k g st.data).base 0 + BitVec.ofInt 64 744 = _
    rw [Env.base_eq hb0]
    rfl
  have hblk : VecHdr.block ⟨g 84, g 82⟩ 16 = jobsW g := rfl
  have hframe : ∀ t < 16, (m0.dmem.get? (fb + BitVec.ofNat 64 744 + BitVec.ofNat 64 t)).isSome ∧
      ¬(widen a σ0).own (fb + BitVec.ofNat 64 744 + BitVec.ofNat 64 t) := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, -⟩ := frame_entry h.toBalanceEntry hS (i := 744 + t) (by omega)
    exact ⟨h1, fun ho => ho.elim h2 (frame_pb h hS (by omega))⟩
  have hinR : ∀ q, InRange (fb + BitVec.ofNat 64 744) 16 q →
      ∃ t < 16, q = fb + BitVec.ofNat 64 744 + BitVec.ofNat 64 t := fun q hq => by
    rw [inRange_iff (by rw [hfr 744 (by omega)]; omega)] at hq
    exact addr_of_range hq.1 hq.2
  have hstkU : ∀ t < Sr + 8, scratchRet m0 S (rspOf st1.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 t) :=
    fun t ht => (callee_stack h.toBalanceEntry hSr hrsp1 (by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
      exact ht)).1
  have hfit : ProverX64V3Clmul.Runtime.GrowFits 16 ⟨g 84, g 82⟩ := by
    obtain ⟨-, -, _, _, _, _, _, -, -, -, _, _, _, _, _, -, -, -, -, -, -, -, hq⟩ := hPI
    have hJ : JobsAt _ g _ := hq.1.1.1.2.2.2.2.2.2.2.2.1
    have hlen : (g 84).toNat ≤ 48 := by
      rw [← h84, hJ.1]
      exact kJobs_len hs hq.1.1.1.1 hq.1.1.2.1
    exact ProverX64V3Clmul.Runtime.GrowFits.of_lt (by decide) (by show (g 84).toNat ≤ _; omega)
  have hdr : GrowOnePreFor 16 rt Sr σ ⟨g 84, g 82⟩ st1.data := by
    refine ⟨.of_sub h.toBalanceEntry.align hrsp1 (by decide) hdf1, callee_rtPreW h hSr hrsp1 hk01.mem hrt1, ?_, h63, ?_, ?_, ?_, ?_⟩
    · show RawVecAt st1.data.dmem (reg st1.data .rdi) _
      rw [hrdi]
      refine ⟨wordAt_of_usizeAt hcapU, ?_⟩
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact wordAt_of_usizeAt hptrU
    · rw [hblk]
      intro x hx
      obtain ⟨-, hnb, hlv⟩ := hB1.2 x (List.mem_append_left _ (List.mem_append_left _ hx))
      exact ⟨hlv, hnb.1, hnb.2.1⟩
    · show Disjoint ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr :: VecHdr.block ⟨g 84, g 82⟩ 16)
      rw [hblk, hrdi]
      unfold stackRegion
      have hst := toNat_sub_ofNat (x := rspOf st1.data) (n := Sr) (by rw [hrsp1, hlf]; omega)
      rw [hrsp1] at hst ⊢
      have hapF : ∀ x ∈ jobsW g, Apart x.1 x.2 (fb + BitVec.ofNat 64 744) 16 := fun x hx =>
        blk_apart hB1 (List.mem_append_left _ (List.mem_append_left _ hx)) (by decide) hframe
      have hapS : ∀ x ∈ jobsW g, Apart x.1 x.2 (fb - BitVec.ofNat 64 Sr) (Sr + 8) := fun x hx =>
        blk_apart hB1 (List.mem_append_left _ (List.mem_append_left _ hx)) (by omega) fun t ht => by
          have := hstkU t ht
          rw [hrsp1] at this
          exact ⟨(stack_entry h this).1, fun ho => ho.elim (stack_entry h this).2 (stack_pb h this)⟩
      refine ⟨fun r hr => ?_, List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) ?_)⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · unfold NoWrap; rw [hfr 744 (by omega)]; omega
        · unfold NoWrap; dsimp only; rw [hst, hlf]; omega
        · exact hWnw r hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · unfold Apart; dsimp only; rw [hfr 744 (by omega), hst, hlf]; omega
        · exact Or.symm (hapF r hr)
      · exact Or.symm (hapS r hr)
      · unfold jobsW
        split <;> simp
    · rintro x ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi] at hin
      obtain ⟨t, ht, rfl⟩ := hinR x hin
      exact entry_not_own hrt1 (hframe t ht).1 (hframe t ht).2
    · intro l hl t ht hin
      rw [hrdi] at hin
      obtain ⟨u, hu, he⟩ := hinR _ hin
      refine (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl t ht ?_
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega)
  have he : callEntry ((cJh s).envAt k g st.data) lf.stop = some (Kraken.Labels.label! pairGrowOneLabel) := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := Stp) hA hok hl he ((hgo σ ⟨g 84, g 82⟩).at hok hl he ⟨hdr, hfit⟩ hr) rfl
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InBlk (jobsW g) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PN rt S σ0 m0 a o s b i) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', h', hpost, hraw, hcap', -, -, hbl', hby, hlive, hmv, hno, -, hh, hdf2⟩ := hq2
  dsimp only at hcap' hby hlive hmv hpost hraw hno
  rw [hrdi] at hraw hno hpost
  rw [hblk] at hpost hlive hmv
  have hcap0 : h'.cap ≠ 0 := fun he => by
    have h1 : h'.cap.toNat = 0 := by rw [he]; rfl
    rw [h1] at hcap'
    omega
  have hblk' : h'.block 16 = [(h'.ptr, 16 * h'.cap.toNat)] := by
    unfold VecHdr.block
    simp only [hcap0, ↓reduceIte]
  rw [hblk'] at hlive hmv hbl'
  -- the gift: the `RawVecInner` in the frame, or the old block
  have hGs : ∀ q, (InRange (fb + BitVec.ofNat 64 744) 16 q ∨ ProverAsm.Statement.TranscriptTier.InRegions (jobsW g) q) →
      InRange (fb + BitVec.ofNat 64 744) 16 q ∨ InBlk (jobsW g) q :=
    fun q hq => hq.imp_right (inBlk_of_inRegions hWnw)
  replace hpost := give_mono hpost (Gr' := InBlk (jobsW g)) fun q hq => inBlk_of_inRegions hWnw hq
  have hcall := rt_call_eff_mixW (B := cG s) (g' := (cbG s).ghosts (cJh s) lf.S ((cJh s).envAt k g st.data) st2.data)
    (p := 8) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := InBlk (jobsW g)) (clim := [(0, 744, 760)])
    (fun q hq => (hGs q hq).imp_left fun hq => by
      rw [inRange_iff (by rw [hfr 744 (by omega)]; omega), hfr 744 (by omega)] at hq
      exact ⟨(0, 744, 760), List.mem_singleton_self _, fb, fsz + 72, hb0, hq.1, by dsimp only; omega⟩)
    (fun q hq => (blk_byte hB1 hq.left.left).1) (fun _ h => h)
    (fun r b' n hr t ht hc => by
      have := cut_bytes (B := cJh s) h hS rfl rfl rfl hA (bCut_nib hA) hr t ht
      exact not_src this.1 this.2.1 (blk_byte hB1 hc.left.left).1)
    (fun r b' n hr t ht => by
      have := cut_bytes (B := cJh s) h hS rfl rfl rfl hA (bCut_nib hA) hr t ht
      exact ⟨entry_not_own hrt1 this.1 this.2.1, this.2.2⟩)
  -- the ghosts after the call
  set g' := (cbG s).ghosts (cJh s) lf.S ((cJh s).envAt k g st.data) st2.data with hg'
  have gv : ∀ j, g' j = gC [] [] [(0, 744, 84), (0, 752, 82)] ((cJh s).envAt k g st.data) st2.data j := fun j => by
    show gC (sigmaOf (cJh s) (cbG s).B lf.S (exOf (cbG s).res (cbG s).resM)) (cbG s).res (cbG s).resM _ _ j = _
    rw [hσ]
    rfl
  have gne : ∀ j, j ≠ 84 → j ≠ 82 → g' j = g j := fun j h1 h2 => by
    rw [gv]
    unfold gC
    simp only [List.find?, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm]
    exact sv_eval_of (fun _ hq => by cases hq) _
  have g84 : g' 84 = h'.cap := by
    rw [gv]
    show word st2.data.dmem (((cJh s).envAt k g st.data).base 0 + BitVec.ofNat 64 744) = _
    rw [Env.base_eq hb0, word_of_usizeAt (usizeAt_of_wordAt hraw.1 h'.cap.isLt), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have g82 : g' 82 = h'.ptr := by
    rw [gv]
    show word st2.data.dmem (((cJh s).envAt k g st.data).base 0 + BitVec.ofNat 64 752) = _
    rw [Env.base_eq hb0]
    have := hraw.2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [word_of_usizeAt (usizeAt_of_wordAt this h'.ptr.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnwN : NoWrap h'.ptr (16 * h'.cap.toNat) := (hbl' _ List.mem_cons_self).2.2
  have hab := bCut_ab (k := k) (B := cG s) h hS rfl rfl rfl (g' := g') (d := st2.data)
    ((gne 17 (by decide) (by decide)).trans (base17 hA)) ((gne 140 (by decide) (by decide)).trans (bCut_nib hA))
    fun _ hq => by cases hq
  refine ⟨hcall, fun q hq => by simp [cbG] at hq,
    fresh2_none (by show (cG s).rs.length ≤ 8; rw [show (cG s).rs = c0.rs ++ [(140, 16)] from rfl, c0_rs]; decide),
    hab.1, hab.2, ?_⟩
  -- the side's facts
  have hlt : (g 84).toNat < h'.cap.toNat := by rw [hcap']; omega
  have hjw' : jobsW g' = [(h'.ptr, 16 * h'.cap.toNat)] := by
    simp only [jobsW, g84, g82, hcap0, ↓reduceIte]
  have hpos' : 0 < 16 * h'.cap.toNat := by
    have : h'.cap.toNat ≠ 0 := fun he => hcap0 (BitVec.eq_of_toNat_eq he)
    omega
  -- the new block's bytes: the runtime's, unmapped or the old block's
  have hnewb : ∀ t < 16 * h'.cap.toNat, σ.own (h'.ptr + BitVec.ofNat 64 t) ∨ (st1.data.dmem.get? (h'.ptr + BitVec.ofNat 64 t)).isNone ∨
      InBlk (jobsW g) (h'.ptr + BitVec.ofNat 64 t) := by
    intro t ht
    rcases hmv with he | hH
    · have hJW : (h'.ptr, 16 * h'.cap.toNat) ∈ jobsW g := by rw [← he]; exact List.mem_singleton_self _
      unfold NoWrap at hnwN
      have e := toNat_add_ofNat h'.ptr t (by omega)
      exact .inr (.inr ⟨_, hJW, show h'.ptr.toNat ≤ _ by omega, show _ < h'.ptr.toNat + 16 * h'.cap.toNat by omega⟩)
    · obtain ⟨-, -, hH⟩ := hH _ List.mem_cons_self
      exact (hH t ht).1.imp_right fun h => h.imp_right (inBlk_of_inRegions hWnw)
  refine PSide.swap h hSr (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost hh (fun q hq => (hGs q hq).imp_left fun hq => by
      obtain ⟨t, ht, rfl⟩ := hinR q hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega))
    (fun q hq ho => (hGs q hq).resolve_left fun hq' => hno q ⟨_, List.mem_singleton_self _, hq'⟩ ho)
    (fun x hx => by rw [hjw', List.mem_singleton] at hx; subst hx; exact hpos')
    (fun x hx => by rw [hjw', List.mem_singleton] at hx; subst hx; exact (hbl' _ List.mem_cons_self).1)
    (by rw [hjw']; exact List.pairwise_singleton _ _)
    (fun x hx hxW => by rw [hlive]; exact List.mem_append_right _ (mem_foldl_erase hxW hx))
    (fun x hx => ?_) (fun x hx t ht => ?_) (fun j hj => gne j (by omega) (by omega)) fun r cs L hB hLk hq => ?_
  · rw [hlive] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact .inr hnewb
    · exact .inl (List.Sublist.subset (foldl_erase_sublist _ _) hx)
  · rw [hjw', List.mem_singleton] at hx
    subst hx
    exact hnewb t ht
  · obtain ⟨hc, hncl, hj, h122', -, hnot⟩ := hq
    have hJ : JobsAt _ g (kJobs a r s cs b i) := hc.1.1.2.2.2.2.2.2.2.2.1
    have hjn := jobs_end hj (by have := hJ.2.1; omega) h122' h122
    rw [hjn, List.take_length] at hnot
    have hlen : (g 84).toNat = (kJobs a r s cs b i).length := by rw [← h84]; exact hJ.1
    have hJ' : JobsAt st2.data.dmem g' (kJobs a r s cs b i) := by
      refine ⟨by rw [gne 83 (by decide) (by decide)]; exact hJ.1, by rw [g84]; omega, ?_, fun h0 => ?_⟩
      · rw [g82]
        refine ⟨by unfold NoWrap at hnwN ⊢; omega, pairsAt_move hJ.2.2.1.2 ?_⟩
        rw [← hlen]
        exact hby
      · rw [g84] at h0
        exact absurd h0 hcap0
    refine ⟨⟨hc.1.jobsAt hs (fun n _ h2 _ h4 => gne n h4 h2) (fun x hx => hB.nw x (List.mem_append_right _ hx))
      hLk hJ', hc.2.1, by rw [gne 96 (by decide) (by decide)]; exact hc.2.2⟩, hncl, hnot, ?_⟩
    rw [gne 83 (by decide) (by decide), g84, h84]
    exact hlt

/-- **After `grow_one`**: from `cG s` to the jobs' reload (`cGr s`), writing nothing; `PN s b i`. -/
theorem cGr_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cG s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own))
    {Sy : SState} (hm : Match ((cG s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cGr s).i))
    (hok : cGChk s Sy = true) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cGr s) (PN rt S σ0 m0 a o s b i) g st' (rtRel (widen a σ0).own) := by
  have hg : gOf [] ((cG s).envAt k g st.data) = g := gOf_nil
  rw [← hg]
  refine kq_next' h hS hA hm (extra := []) (ro := []) (bn := []) (al := []) rfl rfl rfl rfl rfl (by decide) hpc hok
    (fun _ _ h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg]) (by rw [hg]; exact cut_nib rfl rfl hA)
    (fun _ hq => by cases hq) (fun _ hj => absurd hj (Nat.not_lt_zero _)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun _ _ => rfl) fun _ _ _ _ _ _ _ hq => hq

/-- **The jobs reloaded**: from `cGr s`, the new buffer copied to `8`, to the new job's slot (`cN s`, ghost 123
past the jobs, region 8 a part of the new block); `PN s b i`. -/
theorem cN_gr (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cGr s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own))
    {Sy : SState} (hm : Match ((cGr s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cN s).i))
    (hok : cGrChk s Sy = true) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a o s b i)
      (gOf σGr ((cGr s).envAt k g st.data)) st' (rtRel (widen a σ0).own) := by
  simp only [cGrChk, Bool.and_eq_true] at hok
  obtain ⟨he, hcv⟩ := hok
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he
    exact he.1.1.2
  set g' := gOf σGr ((cGr s).envAt k g st.data) with hg'
  have gne : ∀ j, j ≠ 123 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σGr, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  have g123 : g' 123 = off (g 82) (16 * (g 83).toNat) := by
    show g 82 + BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
    rw [shl4 rfl]
  obtain ⟨-, _, _, _, _, -, -, -, hq0⟩ := PSide.parts hA.p
  have hlt0 := hq0.2.2.2
  have h0 : g 84 ≠ 0 := fun he => by rw [he] at hlt0; exact absurd hlt0 (by simp)
  obtain ⟨-, σ1, hnb⟩ := PSide.jobs_new hA.p h0
  have h0r : (cGr s).rs[0]? = some (17, fsz + 72) := rfl
  refine bq_nextW h hS hA (ext := [(140, 16)]) rfl rfl hm hpc he (fun r hr => gne r (by omega))
    ((gne 140 (by decide)).trans (cut_nib rfl rfl hA)) (fun q hq => ?_) (σ1 := σ1) ?_ (by decide)
    (fun x hx => (hx.imp_left fun hx => covered_all (ex := []) (fun _ _ => rfl) hcv hx).imp_right .inl) ?_
  · simp only [List.mem_singleton] at hq
    subst hq
    show g' 82 + BinOp.apply .shl .W64 (g' 83) (BitVec.ofNat 64 4) = _
    rw [cut_base (n := 16) rfl, gne 82 (by decide), gne 83 (by decide), BitVec.ofInt_ofNat, BitVec.add_zero]
    rfl
  · rw [← hg', g123]
    exact hnb.sub (o := 16 * (g 83).toNat) (n' := 16) (by omega) (by decide)
  · refine psideO_leaf h hS (by omega) hA (Balance.region0 hA h0r) hA.p hm hw (fun j hj => gne j (by omega))
      (jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))) fun _ r cs L _ hB hLk hq => ?_
    obtain ⟨hc, hn, hj, hlt⟩ := hq
    have hK : KFacts m0 a s b i i r cs L g st'.data :=
      ⟨blkFacts_keep hs (fun _ _ => rfl) hB.nw hLk hc.1.1, hc.1.2⟩
    exact ⟨⟨hK.ghosts hs hB.nw (fun j hj => gne j (by omega)), hc.2.1, by rw [← hg', gne 96 (by decide)]; exact hc.2.2⟩,
      hn, hj, by rw [← hg', gne 83 (by decide), gne 84 (by decide)]; exact hlt⟩

/-- **`cG s`'s walk**: its one leaf, to the jobs' reload (`cGr s`). -/
theorem cG_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b i : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cG s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cGr s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsK (cG s).i (cG s).S = some [⟨[], S0, .at 4933⟩] →
      cGChk s S0 = true → Eventually (step1 Host.exe)
        (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cGr s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own))
        st :=
    fun hw hc => At2.walk hp hA hw ⟨trivial, trivial⟩
      ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cGr_edge h hS hs hA hm hpc hc⟩, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cG0 w_cG0_ok
  · exact go w_cG1 w_cG1_ok
  · exact go w_cG2 w_cG2_ok

/-- **`cGr s`'s walk**: its one leaf, to the new job's slot (`cN s`). -/
theorem cGr_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b i : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cGr s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsK (cGr s).i (cGr s).S = some [⟨[], S0, .at 4936⟩] →
      cGrChk s S0 = true → Eventually (step1 Host.exe)
        (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own))
        st :=
    fun hw hc => At2.walk hp hA hw ⟨trivial, trivial⟩
      ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cN_gr h hS hs hA hm hpc hc⟩, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cGr0 w_cGr0_ok
  · exact go w_cGr1 w_cGr1_ok
  · exact go w_cGr2 w_cGr2_ok

omit [Host] in
/-- A call's leaf check does not read the leaf's conditions. -/
theorem leafOk_callTo_conds [Kraken.Labels] {A : Cut2} {c : CallB} {cs cs' : List (SBool × Bool)} {S : SState}
    {t : Stop} : leafOk A (.callTo c) ⟨cs, S, t⟩ = leafOk A (.callTo c) ⟨cs', S, t⟩ := rfl

omit [Host] in
/-- The jobs' scan's end test (`RAX & RAX = 0`): ghost `j` zero. -/
theorem test0_eval [Kraken.Labels] {env : Env} {j : Nat} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = decide (env.vars j = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, eq_apply]
  exact decide_eq_decide.mpr ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩

/-- **`cJh s`'s walk**: the new job's slot (`cN s`, room in the jobs' buffer, or after `grow_one` on the full jobs,
the reload between), job `j` (`cJ s`, bytes left), or a stop. -/
theorem cJh_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    {s0 : MachineState} {Stp : MachineState → Prop} (hgo : ∀ σ h', CallTo s0 Stp (Kraken.label! pairGrowOneLabel) (fun m => GrowOnePreFor 16 rt Sr σ h' m ∧ ProverX64V3Clmul.Runtime.GrowFits 16 h') (GrowOnePostFor 16 8 rt Sr σ h'))
    {s b i j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState} (hr : Reaches s0 st)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a o s b i j) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) ∨
      (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cJ s) (PJ rt S σ0 m0 a o s b i j) g st (rtRel (widen a σ0).own)) ∨
      Stp st) st := by
  have hS : fsz ≤ S := by omega
  have go : ∀ {S0 S1 S2 : SState}, run code jumpTargets cutsK (cJh s).i (cJh s).S = some
      [⟨[((SBool.cmp .eq .W64 (.var 83) (.var 84)).not, true),
          (SBool.cmp .eq .W64 (.bin .and .W64 (.var 122) (.var 122)) (.lit 0), true)], S0, .at 4936⟩,
       ⟨[((SBool.cmp .eq .W64 (.var 83) (.var 84)).not, false),
          (SBool.cmp .eq .W64 (.bin .and .W64 (.var 122) (.var 122)) (.lit 0), true)], S1,
          .call pairGrowOneLabel 5021⟩,
       ⟨[(SBool.cmp .eq .W64 (.bin .and .W64 (.var 122) (.var 122)) (.lit 0), false)], S2, .at 5006⟩] →
      cJhChk s S0 S1 S2 = true → Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) ∨
        (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cJ s) (PJ rt S σ0 m0 a o s b i j) g st (rtRel (widen a σ0).own)) ∨
        Stp st) st :=
    fun hw hc => by
      simp only [cJhChk, Bool.and_eq_true] at hc
      have z : ∀ {env : Env} {v : Bool},
          (SBool.cmp .eq .W64 (.bin .and .W64 (.var 122) (.var 122)) (.lit 0)).eval env = v →
          decide (env.vars 122 = 0) = v := fun h => test0_eval.symm.trans h
      exact At2.walkReach hp hA hw ⟨trivial, rfl, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ _ => .done _ (.inl ⟨_, cN_edge h hS hs hA hm hpc hc.1.1
          (of_decide_eq_true (z hc'.2.1)) fun he => ne_of_cond hc'.1 (congrArg BitVec.toNat he)⟩),
         fun st1 hl hr1 => (cG_grow h hSr hgo hs hA (leafOk_callTo_conds.trans hc.1.2) hl rfl (hr.trans hr1)
          (of_decide_eq_true (z hl.2.1.2.1)) (BitVec.eq_of_toNat_eq (eq_of_cond hl.2.1.1))).bind fun st2 h2 => h2.elim
            (fun ⟨_, hG⟩ => ((cG_walk hp h hS hs hG).bind fun _ ⟨_, hR⟩ => cGr_walk hp h hS hs hR).mono
              fun _ hN => .inl hN)
            fun hstop => .done _ (.inr (.inr hstop)),
         fun _ ⟨hm, hc', hpc⟩ _ => .done _ (.inr (.inl ⟨_, cJ_edge h hS hs hA hm hpc hc.2
          (of_decide_eq_false (z hc'.1))⟩)), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJh0 w_cJh0_ok
  · exact go w_cJh1 w_cJh1_ok
  · exact go w_cJh2 w_cJh2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
