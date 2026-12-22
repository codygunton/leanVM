module

public import ProverAsm.Witness.X64.Glue.Announce.Chain
public meta import ProverAsm.Witness.X64.Glue.Announce.Walks

/-!
# The announce chain's pushes, cut by cut

- `cD1_step`: after the seed's `duplex`, the first `do_reserve_and_handle` (the proof empty);
- `cD2_step`: after the fifth scalar's `duplex`, `do_reserve_and_handle` when the proof is full, else the fifth push;
- `cM8_step`: the last push, to the stop;
- `cR1_step` ... `cR8_step`, `cM1_step` ... `cM7_step` (not `cM4`): `cR_step` and `cM_step` at each scalar.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **After the seed's `duplex`**: the first scalar's `do_reserve_and_handle`, on the empty proof. -/
theorem cD1_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no cD1 (P1 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 1) (PR x 1) g' st') ∨ AtStop st') st := by
  obtain ⟨hdf, hB, hrt, hS1⟩ := hA.p
  have hrs : cD1.rs = rs0 ∨ cD1.rs = rsJ := .inl rfl
  have hnJ : cD1.rs ≠ rsJ := by show rs0 ≠ rsJ; decide
  refine At2.walk hp hA wD1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hwi, hrsp, hrdi, hrsi, hrdx, hvec⟩ := wD1_res
  have hrt1 := hx.leaf_rt hA hrs hrt (fun h ↦ absurd h hnJ) hm hwi
  have hv1 := vec_leaf hA hrs hm hvec (bs := []) hrt1 rfl (Nat.zero_le _) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  have hslot : ∀ r b n, (cD1.regions g)[r]? = some (b, n) → 3 ≤ r → ∀ i < n,
      InLim (cD1.envAt k g st.data) [(0, 1208, 1224)] (b + BitVec.ofNat 64 i) ∧ Old x (b + BitVec.ofNat 64 i) :=
    fun r b n hb hr3 ↦ by
      rcases regions_cases hrs hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      · omega
      · omega
      · omega
      · exact absurd h hnJ
  have hPb : ∀ (g' : Nat → BitVec 64) (d : MachineData) (σ' : RtState) (h' : VecHdr),
      (∀ i, i ≠ 50 → i ≠ 21 → g' i = g i) → g' 50 = h'.cap → g' 21 = h'.ptr → RtB x σ' h' d →
      BytesAt d.dmem h'.ptr ([] : List UInt8) → ([] : List UInt8).length + 24 ≤ h'.cap.toNat → d.df = false →
      PR x 1 g' d := fun g' d σ' h' hag h50 h21 hrt' _ hcap hdf' ↦ by
    obtain ⟨cap, ptr⟩ := h'
    simp only [List.length_nil, Nat.zero_add] at h50 h21 hcap
    exact ⟨hdf', hB.congr fun i _ h1 h2 ↦ hag i h2 h1, hS1.congr fun i _ h1 h2 ↦ hag i h2 h1,
      fun h5 ↦ absurd h5 (by decide), ⟨σ', by rw [h50, h21]; exact hrt'⟩,
      ⟨fun i hi ↦ absurd hi (by simp [Ctx.proofBytes]), by rw [h50]; omega⟩⟩
  exact (hx.res_call (A := cD1) (B := cR 1) (Pb := PR x 1) hres hA hrs hB rfl rfl rfl hm hpc hrsp hrdi
    (bs := []) hrsi hrdx wD1_call (by simp) (by decide +kernel) hslot hrt1 hv1 (hm.df.trans hdf) hPb)

/-- **After the fifth scalar's `duplex`**: `do_reserve_and_handle` when the proof is full, else the fifth push. -/
theorem cD2_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no cD2 (PD2 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 5) (PR x 5) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 5) (PM x 5) g' st') ∨ AtStop st') st := by
  obtain ⟨hdf, hB, hS1, hS2, ⟨σc, hrt⟩, hbs, h96⟩ := hA.p
  have hrs : cD2.rs = rs0 ∨ cD2.rs = rsJ := .inl rfl
  have hnJ : cD2.rs ≠ rsJ := by show rs0 ≠ rsJ; decide
  have hlen := length_proofBytes x (n := 4) (by omega)
  have hkeep : ∀ {S : SState} {d : MachineData}, Match (cD2.envAt k g st.data) S d → writesWithin S limW = true →
      BytesAt d.dmem (g 21) (x.proofBytes 4) := fun hm hwi ↦
    bytes_keep hx hbs h96 hrt (by omega) (hm.sameOutside_within hA.wf hwi) fun a h ↦ by
      rcases hx.limW_slot hA hrs h with h | ⟨h, -⟩
      · exact .inl h
      · exact absurd h hnJ
  refine At2.walk hp hA wD2 ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl ⟨gOf (σS 5) (cD2.envAt k g st.data), ?_⟩)), trivial⟩
  · -- the proof is full
    obtain ⟨hwi, hrsp, hrdi, hrsi, hrdx, hvec⟩ := wD2_res
    have hrt1 := hx.leaf_rt hA hrs hrt (fun h ↦ absurd h hnJ) hm hwi
    have hv1 := vec_leaf hA hrs hm hvec hrt1 hlen h96 (hkeep hm hwi)
    have hslot : ∀ r b n, (cD2.regions g)[r]? = some (b, n) → 3 ≤ r → ∀ i < n,
        InLim (cD2.envAt k g st.data) [(0, 1208, 1224)] (b + BitVec.ofNat 64 i) ∧ Old x (b + BitVec.ofNat 64 i) :=
      fun r b n hb hr3 ↦ by
        rcases regions_cases hrs hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
        · omega
        · omega
        · omega
        · exact absurd h hnJ
    have hPb : ∀ (g' : Nat → BitVec 64) (d : MachineData) (σ' : RtState) (h' : VecHdr),
        (∀ i, i ≠ 50 → i ≠ 21 → g' i = g i) → g' 50 = h'.cap → g' 21 = h'.ptr → RtB x σ' h' d →
        BytesAt d.dmem h'.ptr (x.proofBytes 4) → (x.proofBytes 4).length + 24 ≤ h'.cap.toNat → d.df = false →
        PR x 5 g' d := fun g' d σ' h' hag h50 h21 hrt' hby hcap hdf' ↦ by
      obtain ⟨cap, ptr⟩ := h'
      simp only at h50 h21 hcap
      rw [hlen] at hcap
      exact ⟨hdf', hB.congr fun i _ h1 h2 ↦ hag i h2 h1, hS1.congr fun i _ h1 h2 ↦ hag i h2 h1,
        fun _ ↦ hS2.congr fun i _ h1 h2 ↦ hag i h2 h1, ⟨σ', by rw [h50, h21]; exact hrt'⟩,
        ⟨by rw [h21]; exact hby, by rw [h50]; omega⟩⟩
    exact (hx.res_call (A := cD2) (B := cR 5) (Pb := PR x 5) hres hA hrs hB rfl rfl rfl hm hpc hrsp hrdi
      (bs := x.proofBytes 4) (by rw [hlen]; exact hrsi) hrdx wD2_call (by simp) (by decide +kernel) hslot hrt1 hv1
      (hm.df.trans hdf) hPb).mono fun st2 h ↦ h.elim .inl (fun h ↦ .inr (.inr h))
  · -- room: the fifth push
    have hwi := wEdge_within.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrt1 := hx.leaf_rt hA hrs hrt (fun h ↦ absurd h hnJ) hm hwi
    have hroom : 96 + 24 ≤ (g 50).toNat := room_of_full (env := cD2.envAt k g st.data) h96 hc.1
    have e2 : PR x 5 g st1.data := ⟨hm.df.trans hdf, hB, hS1, fun _ ↦ hS2, ⟨σc, hrt1⟩, hkeep hm hwi, by omega⟩
    have hv : (cD2.envAt k g st.data).vars = g := envAt_vars
    have e3 : PR x 5 (gOf (σS 5) (cD2.envAt k g st.data)) st1.data :=
      PR_congr (fun i hi ↦ (gOf_σS hi).trans (congrFun hv i)) e2
    have e4 : gOf (σS 5) (cD2.envAt k g st.data) 20 = gOf (σS 5) (cD2.envAt k g st.data) 21 +
        BitVec.ofNat 64 (24 * (5 - 1)) := by
      rw [gOf_σS20, gOf_σS (by decide)]
    exact hx.edge (B := cM 5) (Pb := PM x 5) hA hrs hB hm hpc wD2_edge (by decide +kernel)
      (fun h ↦ absurd h hnJ) hrt1 rfl (.inr ⟨5, by omega, rfl, rfl, rfl, rfl, by omega⟩) ⟨e3, e4⟩

/-- **The last push**, to the stop: the proof's eight scalars. -/
theorem cM8_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cM 8) (PM x 8) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no cE (PE x) g' st') st := by
  obtain ⟨⟨hdf, hB, hS1, hS2, ⟨σc, hrt⟩, hprf⟩, h20⟩ := hA.p
  have hrs : (cM 8).rs = rs0 ∨ (cM 8).rs = rsJ := .inr rfl
  have hroom : 24 * 8 ≤ (g 50).toNat := hprf.2
  have hslotb : (cM 8).rs = rsJ → ∀ i < 24, ProverAsm.Statement.TranscriptTier.InRegions
      ((⟨g 50, g 21⟩ : VecHdr).block 1) (g 20 + BitVec.ofNat 64 i) := fun _ i hi ↦
    slot_in_block (j := 8) (by omega) hroom h20 hi
  refine At2.walk hp hA wM8 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨gOf [] ((cM 8).envAt k g st.data), ?_⟩,
    trivial⟩
  have hwi := wEdge_within.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrt1 := hx.leaf_rt hA hrs hrt hslotb hm hwi
  have hbytes := hx.push_bytes hA rfl hB (j := 8) (by omega) (by omega) hrt hprf h20 hm hwi wM8_slot
  have e2 : PE x g st1.data := ⟨hm.df.trans hdf, hB, hS1, hS2 (by omega), ⟨σc, hrt1⟩, hbytes, hroom⟩
  exact hx.edge (B := cE) (Pb := PE x) hA hrs hB hm hpc wM8_edge (by decide +kernel)
    (fun _ i hi ↦ slot_old hrt (j := 8) (by omega) hroom h20 hi) hrt1 rfl (.inl ⟨rfl, rfl, rfl⟩) e2


/-! ## At each scalar -/

theorem cR1_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 1) (PR x 1) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 1) (PM x 1) g' st') st :=
  cR_step hp hx (j := 1) (by decide) (by decide) wR1 wR1_edge wEdge_within.1 (by decide +kernel) hA

theorem cR2_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 2) (PR x 2) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 2) (PM x 2) g' st') st :=
  cR_step hp hx (j := 2) (by decide) (by decide) wR2 wR2_edge wEdge_within.2.1 (by decide +kernel) hA

theorem cR3_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 3) (PR x 3) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 3) (PM x 3) g' st') st :=
  cR_step hp hx (j := 3) (by decide) (by decide) wR3 wR3_edge wEdge_within.2.2.1 (by decide +kernel) hA

theorem cR4_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 4) (PR x 4) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 4) (PM x 4) g' st') st :=
  cR_step hp hx (j := 4) (by decide) (by decide) wR4 wR4_edge wEdge_within.2.2.2.1 (by decide +kernel) hA

theorem cR5_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 5) (PR x 5) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 5) (PM x 5) g' st') st :=
  cR_step hp hx (j := 5) (by decide) (by decide) wR5 wR5_edge wEdge_within.2.2.2.2.1 (by decide +kernel) hA

theorem cR6_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 6) (PR x 6) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 6) (PM x 6) g' st') st :=
  cR_step hp hx (j := 6) (by decide) (by decide) wR6 wR6_edge wEdge_within.2.2.2.2.2.1 (by decide +kernel) hA

theorem cR7_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 7) (PR x 7) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 7) (PM x 7) g' st') st :=
  cR_step hp hx (j := 7) (by decide) (by decide) wR7 wR7_edge wEdge_within.2.2.2.2.2.2.1 (by decide +kernel) hA

theorem cR8_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cR 8) (PR x 8) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no (cM 8) (PM x 8) g' st') st :=
  cR_step hp hx (j := 8) (by decide) (by decide) wR8 wR8_edge wEdge_within.2.2.2.2.2.2.2.1 (by decide +kernel) hA

theorem cM1_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM 1) (PM x 1) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 2) (PR x 2) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 2) (PM x 2) g' st') ∨ AtStop st') st :=
  cM_step hp hx hres (j := 1) (by decide) (by decide) (by decide) wM1 wM1_res wM1_slot.1 wM1_call
    (by decide +kernel) wEdge_within.2.2.2.2.2.2.2.2.1 wM1_slot.2 wM1_edge (by decide +kernel) hA

theorem cM2_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM 2) (PM x 2) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 3) (PR x 3) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 3) (PM x 3) g' st') ∨ AtStop st') st :=
  cM_step hp hx hres (j := 2) (by decide) (by decide) (by decide) wM2 wM2_res wM2_slot.1 wM2_call
    (by decide +kernel) wEdge_within.2.2.2.2.2.2.2.2.2.1 wM2_slot.2 wM2_edge (by decide +kernel) hA

theorem cM3_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM 3) (PM x 3) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 4) (PR x 4) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 4) (PM x 4) g' st') ∨ AtStop st') st :=
  cM_step hp hx hres (j := 3) (by decide) (by decide) (by decide) wM3 wM3_res wM3_slot.1 wM3_call
    (by decide +kernel) wEdge_within.2.2.2.2.2.2.2.2.2.2.1 wM3_slot.2 wM3_edge (by decide +kernel) hA

theorem cM5_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM 5) (PM x 5) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 6) (PR x 6) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 6) (PM x 6) g' st') ∨ AtStop st') st :=
  cM_step hp hx hres (j := 5) (by decide) (by decide) (by decide) wM5 wM5_res wM5_slot.1 wM5_call
    (by decide +kernel) wEdge_within.2.2.2.2.2.2.2.2.2.2.2.1 wM5_slot.2 wM5_edge (by decide +kernel) hA

theorem cM6_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM 6) (PM x 6) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 7) (PR x 7) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 7) (PM x 7) g' st') ∨ AtStop st') st :=
  cM_step hp hx hres (j := 6) (by decide) (by decide) (by decide) wM6 wM6_res wM6_slot.1 wM6_call
    (by decide +kernel) wEdge_within.2.2.2.2.2.2.2.2.2.2.2.2.1 wM6_slot.2 wM6_edge (by decide +kernel) hA

theorem cM7_step (hp : Placed code k) (hx : Ok x) (hres : ReserveSpec x.rt x.Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no (cM 7) (PM x 7) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no (cR 8) (PR x 8) g' st') ∨
      (∃ g', At2 k x.m0 8 x.Out no (cM 8) (PM x 8) g' st') ∨ AtStop st') st :=
  cM_step hp hx hres (j := 7) (by decide) (by decide) (by decide) wM7 wM7_res wM7_slot.1 wM7_call
    (by decide +kernel) wEdge_within.2.2.2.2.2.2.2.2.2.2.2.2.2.1 wM7_slot.2 wM7_edge (by decide +kernel) hA

end

end

end ProverAsm.Witness.X64.Glue.Announce
