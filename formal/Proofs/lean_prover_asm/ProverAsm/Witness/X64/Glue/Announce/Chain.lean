module

public import ProverAsm.Witness.X64.Glue.Announce.Push
public meta import ProverAsm.Witness.X64.Glue.Announce.Walks

/-!
# The announce chain's pushes

- `cR_step`: after scalar `j`'s `do_reserve_and_handle`, the edge to its push (`cM j`), the slot made;
- `cM_step`: scalar `j`'s push (`j` neither the fourth nor the last), then `do_reserve_and_handle` when the proof is
  full (to `cR (j + 1)`) or the next push (`cM (j + 1)`);
- `full`, `room_of_full`: the test whether the proof is full, and the room it leaves when it is not.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Transcript.X64Tier (inRange_add)

set_option Elab.async false

@[expose] public section

/-- The test whether the proof, `len` bytes in, is full: `cap - len ≤ 23`, the capacity ghost 50. -/
def full (len : Nat) : SBool :=
  .or (.cmp .ult .W64 (.bin .sub .W64 (.var 50) (.lit len)) (.lit 23))
    (.cmp .eq .W64 (.bin .sub .W64 (.var 50) (.lit len)) (.lit 23))

/-- **Room for a scalar**: a proof `len` bytes in that is not full has room for `24` more. -/
theorem room_of_full [Kraken.Labels] {env : Env} {len : Nat} (hlen : len ≤ (env.vars 50).toNat)
    (h : (full len).eval env = false) : len + 24 ≤ (env.vars 50).toNat := by
  simp only [full, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  have hl : len < 2 ^ 64 := Nat.lt_of_le_of_lt hlen (BitVec.isLt _)
  have hs : (env.vars 50 - BitVec.ofNat 64 len).toNat = (env.vars 50).toNat - len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]; exact hlen),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  have h1' : ¬ (env.vars 50 - BitVec.ofNat 64 len).toNat < 23 := by
    intro hc
    have : (env.vars 50 - BitVec.ofNat 64 len).ult (BitVec.ofNat 64 23) = true := by
      rw [BitVec.ult]; exact decide_eq_true hc
    rw [this] at h1; cases h1
  have h2' : (env.vars 50 - BitVec.ofNat 64 len).toNat ≠ 23 := fun hc ↦ h2 (BitVec.eq_of_toNat_eq hc)
  omega

section
variable [Host] {k : Nat} {x : Ctx}

/-- The frame word `o(%rsp)` at a leaf, from the newest writes over it. -/
theorem wordFrame_leaf {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {o : Nat} (ho : o + 16 ≤ 2896) {v : Sym}
    (hw : ∀ t < 8, findWrite 0 (o + 8 + t) (S.mem ++ S.known) = some (v, t)) :
    WordAt d.dmem (frameAt x.m0 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some ((A.envAt k g st.data).base 0, 2896) := by
    have : (A.envAt k g st.data).regions[0]? = some (g 17, 2896) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get]
      rcases hrs with hrs | hrs <;> rw [hrs] <;> rfl
    rw [this, Env.base_eq this]
  rw [← frameAt_base hA hrs st.data o]
  exact wordAt_leaf hm hb0 (by omega) hw

theorem envAt_vars {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} : (A.envAt k g d).vars = g := rfl

omit [Host] in
theorem frameAt_add (m : MachineData) (o n : Nat) : frameAt m o + BitVec.ofNat 64 n = frameAt m (o + n) := by
  unfold frameAt ProverAsm.Statement.Commit.off
  rw [addr_add]

/-- **The proof's `Vec` at a leaf**: its header's words, its block live and holding `bs`. -/
theorem vec_leaf {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {cap ptr : Sym} {len : Nat} (hv : VecLeaf S cap ptr len)
    {σc : RtState} (hr : RtB x σc ⟨cap.eval (A.envAt k g st.data), ptr.eval (A.envAt k g st.data)⟩ d)
    {bs : List UInt8} (hlen : bs.length = len) (hle : len ≤ (cap.eval (A.envAt k g st.data)).toNat)
    (hbs : BytesAt d.dmem (ptr.eval (A.envAt k g st.data)) bs) :
    BytesVecAt σc d.dmem (frameAt x.m0 1200)
      ⟨cap.eval (A.envAt k g st.data), ptr.eval (A.envAt k g st.data)⟩ bs := by
  have hl : len < 2 ^ 64 := Nat.lt_of_le_of_lt hle (BitVec.isLt _)
  refine ⟨⟨wordFrame_leaf hA hrs hm (o := 1200) (by omega) fun t ht ↦ (hv t ht).1, ?_, ?_, by rw [hlen]; exact hle⟩,
    fun b hb ↦ ⟨hr.blk_live hb, (hr.1.2.1.2.2 b (hr.blk_live hb)).1, (hr.1.2.1.2.2 b (hr.blk_live hb)).2.1⟩, hbs⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, frameAt_add]
    exact wordFrame_leaf hA hrs hm (o := 1208) (by omega) fun t ht ↦ (hv t ht).2.1
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, frameAt_add, hlen]
    have := wordFrame_leaf hA hrs hm (o := 1216) (by omega) fun t ht ↦ (hv t ht).2.2
    rwa [show (Sym.lit len).eval (A.envAt k g st.data) = BitVec.ofNat 64 len from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl] at this

/-- **After scalar `j`'s `do_reserve_and_handle`**: the edge to its push, the slot `24 (j - 1)` bytes into the
proof's block. -/
theorem cR_step (hp : Placed code k) (hx : Ok x) {j : Nat} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) {S : SState}
    (hw : run code jt cuts (cR j).i (cR j).S = some [⟨[], S, .at (mI j)⟩])
    (hok : edgeOkF 18 (σS j) (cR j) (cM j) 3 S limW = true) (hwi : writesWithin S limW = true)
    (hcov : ∀ q ∈ (cR j).dirty ++ limW,
      (q.1 = 0 ∧ covered (σS j) [] (cR j) (cM j) q = true) ∨ (q.1 = 3 ∧ q.2.2 ≤ 24))
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cR j) (PR x j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM j) (PM x j) g' st') st := by
  obtain ⟨hdf, hB, hS1, hS2, ⟨σc, hrt⟩, hprf⟩ := hA.p
  have hrs : (cR j).rs = rs0 ∨ (cR j).rs = rsJ := .inl rfl
  have hnJ : (cR j).rs ≠ rsJ := by show rs0 ≠ rsJ; decide
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf (σS j) ((cR j).envAt k g st.data), ?_⟩, trivial⟩
  have hrt1 := hx.leaf_rt hA hrs hrt (fun h ↦ absurd h hnJ) hm hwi
  have hprf1 : Prf x (j - 1) g st1.data := hprf.keep hx hrt (by omega) (hm.sameOutside_within hA.wf hwi)
    fun a h ↦ by
      rcases hx.limW_slot hA hrs h with h | ⟨h, -⟩
      · exact .inl h
      · exact absurd h hnJ
  have hroom : 24 * j ≤ (g 50).toNat := by have := hprf.2; rw [show j - 1 + 1 = j by omega] at this; exact this
  have e2 : PR x j g st1.data := ⟨hm.df.trans hdf, hB, hS1, hS2, ⟨σc, hrt1⟩, hprf1⟩
  have hv : ((cR j).envAt k g st.data).vars = g := envAt_vars
  have e3 : PR x j (gOf (σS j) ((cR j).envAt k g st.data)) st1.data :=
    PR_congr (fun i hi ↦ (gOf_σS hi).trans (congrFun hv i)) e2
  have e4 : gOf (σS j) ((cR j).envAt k g st.data) 20 = gOf (σS j) ((cR j).envAt k g st.data) 21 +
      BitVec.ofNat 64 (24 * (j - 1)) := by
    rw [gOf_σS20, gOf_σS (by decide)]
  exact hx.edge (B := cM j) (Pb := PM x j) hA hrs hB hm hpc hok hcov (fun h ↦ absurd h hnJ) hrt1 rfl
    (.inr ⟨j, hj1, rfl, rfl, rfl, rfl, hroom⟩) ⟨e3, e4⟩

/-- **Scalar `j`'s push** (not the fourth nor the last): then `do_reserve_and_handle` when the proof is full, or the
next push. -/
theorem cM_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {j : Nat} (hj1 : 1 ≤ j)
    (hj7 : j ≤ 7) (hj4 : j ≠ 4) {S0 S1 : SState}
    (hw : run code jt cuts (cM j).i (cM j).S = some [⟨[(full (24 * j), true)], S0, .call reserveSym (rI (j + 1))⟩,
      ⟨[(full (24 * j), false)], S1, .at (mI (j + 1))⟩])
    (hres0 : ResLeaf S0 (.var 50) (.var 21) (24 * j)) (hslot0 : SlotW S0 j)
    (hcall : callOk2 [] [] resV (cM j) (cR (j + 1)) 3 S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true)
    (hcov0 : ∀ q ∈ (cM j).dirty ++ limW ++ [(0, 1208, 1224), (3, 0, 24)],
      (q.1 < 3 ∧ covered [] (exOf [] resV) (cM j) (cR (j + 1)) q = true) ∨ (3 ≤ q.1 ∧ q.2.2 ≤ 24))
    (hw1 : writesWithin S1 limW = true) (hslot1 : SlotW S1 j)
    (hedge : edgeOkF 18 (σS (j + 1)) (cM j) (cM (j + 1)) 3 S1 limW = true)
    (hcov1 : ∀ q ∈ (cM j).dirty ++ limW,
      (q.1 = 0 ∧ covered (σS (j + 1)) [] (cM j) (cM (j + 1)) q = true) ∨ (q.1 = 3 ∧ q.2.2 ≤ 24))
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM j) (PM x j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR (j + 1)) (PR x (j + 1)) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM (j + 1)) (PM x (j + 1)) g' st') ∨ AtStop st') st := by
  obtain ⟨⟨hdf, hB, hS1, hS2, ⟨σc, hrt⟩, hprf⟩, h20⟩ := hA.p
  have hrs : (cM j).rs = rs0 ∨ (cM j).rs = rsJ := .inr rfl
  have hroom : 24 * j ≤ (g 50).toNat := by have := hprf.2; rw [show j - 1 + 1 = j by omega] at this; exact this
  have hslotb : (cM j).rs = rsJ → ∀ i < 24, ProverAsm.Statement.TranscriptTier.InRegions
      ((⟨g 50, g 21⟩ : VecHdr).block 1) (g 20 + BitVec.ofNat 64 i) := fun _ i hi ↦ slot_in_block hj1 hroom h20 hi
  have hret : (cM j).ret = rI (j + 1) := by simp [cM, hj4]
  refine At2.walk hp hA hw ⟨by show (Host.addrOf (k + (cM j).ret)).toBitVec = _; rw [hret], trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl ⟨gOf (σS (j + 1)) ((cM j).envAt k g st.data), ?_⟩)), trivial⟩
  · -- the proof is full: `do_reserve_and_handle`
    obtain ⟨hwi, hrsp, hrdi, hrsi, hrdx, hvec⟩ := hres0
    have hrt1 := hx.leaf_rt hA hrs hrt hslotb hm hwi
    have hbytes := hx.push_bytes hA rfl hB hj1 (by omega) hrt hprf h20 hm hwi hslot0
    have hlen := length_proofBytes x (n := j) (by omega)
    have hv1 := vec_leaf hA hrs hm hvec hrt1 hlen hroom hbytes
    have hslot : ∀ r b n, ((cM j).regions g)[r]? = some (b, n) → 3 ≤ r → ∀ i < n,
        InLim ((cM j).envAt k g st.data) [(0, 1208, 1224), (3, 0, 24)] (b + BitVec.ofNat 64 i) ∧
          Old x (b + BitVec.ofNat 64 i) := fun r b n hb hr3 i hi ↦ by
      have hr4 : r < 4 := by have := regions_lt hb; simpa [cM, rsJ, rs0] using this
      obtain ⟨-, -, rfl, rfl⟩ := ((regions_cases hrs hb).resolve_left (by omega)).resolve_left (by omega)
        |>.resolve_left (by omega)
      obtain rfl : r = 3 := by omega
      have hnw := hA.wf.noWrap 3 (g 20) 24 hb
      refine ⟨⟨(3, 0, 24), by simp, g 20, 24, hb, ?_, ?_⟩, slot_old hrt hj1 hroom h20 hi⟩ <;>
        dsimp only <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
    have hPb : ∀ (g' : Nat → BitVec 64) (d : MachineData) (σ' : RtState) (h' : VecHdr),
        (∀ i, i ≠ 50 → i ≠ 21 → g' i = g i) → g' 50 = h'.cap → g' 21 = h'.ptr → RtB x σ' h' d →
        BytesAt d.dmem h'.ptr (x.proofBytes j) → (x.proofBytes j).length + 24 ≤ h'.cap.toNat → d.df = false →
        PR x (j + 1) g' d := fun g' d σ' h' hag h50 h21 hrt' hby hcap hdf' ↦ by
      obtain ⟨cap, ptr⟩ := h'
      simp only at h50 h21 hcap
      rw [hlen] at hcap
      have hprf' : Prf x (j + 1 - 1) g' d := by
        rw [Nat.add_sub_cancel]; exact ⟨by rw [h21]; exact hby, by rw [h50]; omega⟩
      exact ⟨hdf', hB.congr fun i _ h1 h2 ↦ hag i h2 h1, hS1.congr fun i _ h1 h2 ↦ hag i h2 h1,
        fun h5 ↦ (hS2 (by omega)).congr fun i _ h1 h2 ↦ hag i h2 h1, ⟨σ', by rw [h50, h21]; exact hrt'⟩, hprf'⟩
    exact (hx.res_call (A := cM j) (B := cR (j + 1)) (Pb := PR x (j + 1)) hres hA hrs hB rfl rfl rfl hm hpc hrsp
      hrdi (bs := x.proofBytes j) (by rw [hlen]; exact hrsi) hrdx hcall (by simp) hcov0 hslot hrt1 hv1
      (hm.df.trans hdf) hPb).mono fun st2 h ↦ h.elim .inl (fun h ↦ .inr (.inr h))
  · -- room: the next push
    have hrt1 := hx.leaf_rt hA hrs hrt hslotb hm hw1
    have hbytes := hx.push_bytes hA rfl hB hj1 (by omega) hrt hprf h20 hm hw1 hslot1
    have hroom' : 24 * j + 24 ≤ (g 50).toNat := room_of_full (env := (cM j).envAt k g st.data) hroom hc.1
    have hprf1 : Prf x (j + 1 - 1) g st1.data := by rw [Nat.add_sub_cancel]; exact ⟨hbytes, by omega⟩
    have e2 : PR x (j + 1) g st1.data := ⟨hm.df.trans hdf, hB, hS1, fun h5 ↦ hS2 (by omega), ⟨σc, hrt1⟩, hprf1⟩
    have hv : ((cM j).envAt k g st.data).vars = g := envAt_vars
    have e3 : PR x (j + 1) (gOf (σS (j + 1)) ((cM j).envAt k g st.data)) st1.data :=
      PR_congr (fun i hi ↦ (gOf_σS hi).trans (congrFun hv i)) e2
    have e4 : gOf (σS (j + 1)) ((cM j).envAt k g st.data) 20 = gOf (σS (j + 1)) ((cM j).envAt k g st.data) 21 +
        BitVec.ofNat 64 (24 * (j + 1 - 1)) := by
      rw [gOf_σS20, gOf_σS (by decide)]
    exact hx.edge (B := cM (j + 1)) (Pb := PM x (j + 1)) hA hrs hB hm hpc hedge hcov1
      (fun _ i hi ↦ slot_old hrt hj1 hroom h20 hi) hrt1 rfl (.inr ⟨j + 1, by omega, rfl, rfl, rfl, rfl, by omega⟩)
      ⟨e3, e4⟩

end

end

end ProverAsm.Witness.X64.Glue.Announce
