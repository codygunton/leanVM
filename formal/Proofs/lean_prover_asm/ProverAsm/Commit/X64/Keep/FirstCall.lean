module

public import ProverAsm.Commit.X64.Keep.ClaimRead
import ProverAsm.Heavy

/-!
# The read bytes in place at `transform`'s first call

`first_transform_inv`: from `commit_keeping`'s start at directive 3267, the machine reaches a stop or `transform`'s
entry for the first window, where the invariant of the Merkle sink's job with the read bytes (`readJob`) holds.

The environment word comes from the loop's head: `cL` knows the builder's address at `296(%rsp)` (`builderW`), and the
walk to the call does not write it. Every other read byte is as at the start: the fragment's memory changes only in the
frame's slots, in what code that dispatches may write and where there was no data memory (`FragSame`). `CommitPre` puts
the round constants off these, and from two threads on the GOT slot of `__errno_location` (`errno_start`). `ReadStart`
asks it, at the start, of the other tables, of the `call_mut` slot, and of that GOT slot with one thread.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The start's premise -/

section
variable [Kraken.Labels]

/-- The byte `q` at the start `m0` is off what the fragment writes: not on the stack below RSP, none of the runtime's,
in no worker's scratch, none of the memory the pool's threads write, and not in the frame. -/
def OffStart (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (q : BitVec 64) : Prop :=
  ¬ scratch m0 S q ∧ ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧
    ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧ ¬ Fragment.InFrag m0 2888 q

/-- **What `CommitPre` does not say of the read bytes' place at the start**: `absorb`'s tables but the round constants
are data memory off what the fragment writes, the `call_mut` slot is off it, and, with fewer than two threads, the GOT
slot of `__errno_location` is data memory off it. It says nothing of the tables' values. -/
structure ReadStart (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m0 : MachineData) :
    Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q
  slot : ∀ q, InRange claimOnceSlot.1 8 q → OffStart S σ0 T pool wp sc m0 q
  errno : T < 2 → ∀ q, InRange (gotAddr "__errno_location") 8 q →
    (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q

omit [Kraken.Labels] in
/-- A byte off the environment word is as at the start. -/
theorem readByte_start {m0 : MachineData} {q : BitVec 64} (hn : ¬ InRange (frameAt m0 296) 8 q)
    (hm : (m0.dmem.get? q).isSome) : m0.dmem.get? q = some (readByte m0 q) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  rw [readByte, ite_eq_right (show ¬ (q - frameAt m0 296).toNat < 8 from hn), hv]
  rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **A byte off what the fragment writes is as at the start** along the fragment. -/
theorem offStart_same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {d : MachineData}
    (hf : FragSame S σ0 pool wp T sc m0 d) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (hq : OffStart S σ0 T pool wp sc m0 q) : d.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have unm : ¬ (m0.dmem.get? q).isNone := fun hu => by
    rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  refine hf q ?_
  rintro (hw | (hw | hw | hw | hw | (⟨i, hi, hw | hw⟩ | hw | hw)) | hw)
  · exact h5 (slotW_frag h hw)
  · exact h1 hw
  · exact h2 hw
  · exact unm hw
  · exact h4 hw
  · exact h3 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hw⟩
  · exact h3 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hw⟩
  · exact h2 hw
  · exact unm hw
  · exact unm hw

/-- **The environment word at a cut** whose words hold the builder's address (`builderW`). -/
theorem env_cut {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hw : builderW ∈ A.words) : ∀ i < 8,
      st.data.dmem.get? (frameAt m0 296 + BitVec.ofNat 64 i) = some (byteOf (frameAt m0 1344) i) := by
  intro i hi
  have hk := hA.m.known builderW hw i hi
  have hb := base0 hA hrs st.data
  simp only [builderW, Sym.eval] at hk
  rw [hb] at hk
  have e1 : Fragment.fragBase m0 + BitVec.ofNat 64 (304 + i) = frameAt m0 296 + BitVec.ofNat 64 i := by
    rw [Fragment.fragBase_add m0 (by omega), show 304 + i - 8 = 296 + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    rfl
  have e2 : Fragment.fragBase m0 + BitVec.ofInt 64 (1352 : Int) = frameAt m0 1344 := by
    rw [show BitVec.ofInt 64 (1352 : Int) = BitVec.ofNat 64 1352 from rfl, Fragment.fragBase_add m0 (by omega)]
    rfl
  rwa [e1, e2] at hk

/-- **Each read byte at a state of the fragment** whose environment word holds the builder's address: protected
(`Prot`), off the builder's header, and at its value. -/
theorem read_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d)
    (henv : ∀ i < 8, d.dmem.get? (frameAt m0 296 + BitVec.ofNat 64 i) = some (byteOf (frameAt m0 1344) i))
    {q : BitVec 64} (hq : q ∈ readAddrs m0) :
    Prot σ0 T sc m0 q ∧ ¬ InRange (frameAt m0 1344) 328 q ∧ d.dmem.get? q = some (readByte m0 q) := by
  have hF := h.2.2.1
  -- a byte off what the fragment writes
  have off : ∀ q, (m0.dmem.get? q).isSome → OffStart S σ0 T pool wp sc m0 q →
      Prot σ0 T sc m0 q ∧ ¬ InRange (frameAt m0 1344) 328 q ∧ d.dmem.get? q = some (readByte m0 q) := fun q hm ho =>
    ⟨⟨ho.2.1, hm, ho.2.2.1⟩, fun hin => ho.2.2.2.2 (hF.inFrag_slot (by decide) hin), by
      rw [offStart_same h hf hm ho]
      exact readByte_start (fun hin => ho.2.2.2.2 (hF.inFrag_slot (by decide) hin)) hm⟩
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  obtain ⟨-, -, -, -, -, -, -, -, hvt0, hrc, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · -- the round constants
      have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hm : Mapped m0.dmem ProverAsm.Statement.TranscriptTier.rcAddr 192 := rcBytes_length ▸ mapped_of_bytes hrc
      have hro : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ roK :=
        List.mem_append_right _ List.mem_cons_self
      have hin : InRange ProverAsm.Statement.TranscriptTier.rcAddr 192
          (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := Runtime.inRange_add hi8
      have hsl : ∀ {o n : Nat}, (o, n) ∈ frameOffs → 0 < n → o + n ≤ 2888 →
          ¬ InRange (frameAt m0 o) n (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
        fun hm hn hle he => hap _ (slot_loc h hm le_rfl le_rfl hle hn he) ⟨_, roK_rs hro, hin⟩
      refine ⟨prot_rs h (roK_rs hro) hm hin, hsl (by decide) (by decide) (by decide), ?_⟩
      exact (rodata_same h hS hf (.inr hro) hi8 (hm i hi8)).trans
        (readByte_start (hsl (by decide) (by decide) (by decide)) (hm i hi8))
    · exact off _ (hR.tab t ht hl _ hin).1 (hR.tab t ht hl _ hin).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact off _ (hvt0.1.1 i hi) (hR.slot _ hin)
    · -- the environment word
      refine ⟨prot_frame h hS (hF.inFrag_slot (o := 296) (n := 8) (by decide) hin),
        (slot_off h (o := 1344) (n := 328) (o' := 296) (n' := 8) (by decide) (by decide) (by decide) hin).2, ?_⟩
      have hi8 : i < 8 := hi
      rw [henv i hi8, readByte, add_sub_toNat _ (by omega), ite_eq_left hi8]
    · by_cases hT : 2 ≤ T
      · obtain ⟨hm, -, ho, -, hsc, hfr, -⟩ := errno_start h hT hin
        have hro : ThreadRo (gotAddr "__errno_location" + BitVec.ofNat 64 i) :=
          .inl (.inl ⟨"__errno_location", by decide, hin⟩)
        refine ⟨⟨ho, hm, hsc⟩, fun hs => hfr (hF.inFrag_slot (by decide) hs), ?_⟩
        exact (threadRo_same h hf hT hro).trans
          (readByte_start (fun hs => hfr (hF.inFrag_slot (by decide) hs)) hm)
      · exact off _ (hR.errno (by omega) _ hin).1 (hR.errno (by omega) _ hin).2

/-- **The job's invariant with the read bytes at a state of the fragment** from the one without. -/
theorem readInv_frag (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) {σp : RtState} {dp d : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hf : FragSame S σ0 pool wp T sc m0 d)
    (henv : ∀ i < 8, d.dmem.get? (frameAt m0 296 + BitVec.ofNat 64 i) = some (byteOf (frameAt m0 1344) i))
    (hI : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves [] (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d.dmem) :
    MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      d.dmem := by
  have hups := (ups_of_pin hps).1
  have hreg : merkleRegions (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut [] = (frameAt m0 1344, mbBytes) :: builderBlocks lanes m0 pin.np pin.up pin.ups := by
    simp only [merkleRegions, builderBlocks, builderRegions, List.map_nil, List.append_nil, Option.toList,
      List.tail_cons, hups]
    rfl
  refine readInv_of hI fun q hq => ?_
  obtain ⟨hP, hn, hv⟩ := read_byte h hS hR hf henv hq
  refine ⟨hv, fun ha => hP.not_rtMem ha.1, not_free_of_prot hP, fun r hr hin => ?_⟩
  rw [hreg] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hn hin
  · exact not_new_of hP.1 hP.2.1 ((hps.2.2.1.2.1 r hr (pos_of_inRange hin)).byte hin)

/-! ## The first call -/

/-- **`J` before the first window**: Keep's `J` (`JInst` with the Merkle sink's model) with no window done. -/
def firstJ (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (msg : List K)
    (pin : JPins) : JRel :=
  fun os i σ lines d => i = 0 ∧ JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin os i σ lines d

/-- **`transform`'s entry for the first window**, in the state `s`: the pins' entry, the loop's head `cL` with every
window left (ghosts `48`, `38`), and the walk from there to the call. -/
def FirstCall (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (m0 : MachineData) (lanes : Nat) (cx : Ctx) (pin : JPins) (s : MachineState) : Prop :=
  (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
    s.pc = Kraken.label! transformLabel ∧ rspOf s.data = Fragment.fragBase m0 ∧
    reg s.data .r9 = (keepSink m0).data ∧
    ∃ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL
        (PL rt σ0 T pool wp cell sc m0 (firstJ cx σ0 T sc lanes m0 msg pin)) g st (relK σ0 T sc m0) ∧
      (g 48).toNat = 2 ^ (g 38).toNat ∧ Match (cL.envAt k g st.data) wL.S0 s.data

/-- **At `transform`'s first call the invariant with the read bytes holds**: Keep's `J` gives the builder's part, `cL`
the environment word, and the start the other bytes. -/
theorem first_inv (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) {s : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    (readJob cx σ0 T sc lanes m0 msg pin a).Inv s.data.dmem := by
  obtain ⟨⟨σp, dp, hps⟩, -, -, -, g, st, hA, -, hm⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, σ, lines, ev, tb, -, -, -, -, -, -, hJ⟩ := hA.p
  have hF := h.2.2.1
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨-, -, hwr⟩ := wL_ok
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hJ1 := jFrame (σ0 := σ0) (T := T) (sc := sc) (keepModel_frame (cx := cx) (msg := msg) hps) _ _ _ _ _ _ hJ
    (hm.kept_ro hA.wf) (hs1.mono fun a ha =>
      ⟨prot_frame h hS (slotW_frag h (slotW_of_inLim hF.1 hF.2.1 h0 (by decide) ha)),
        (lim_frame h h0 (o := 1344) (n := 328) (by decide) (by decide) ha).2⟩)
  obtain ⟨-, -, -, st', fp, done, -, -, -, ⟨x, -, hI, -⟩, -⟩ := hJ1
  refine readInv_frag h hS hR hps (fragSame_leaf h hA hrs (by decide) hm (by decide) hwr) (fun i hi => ?_) hI
  -- the walk does not write the environment word
  rw [← env_cut hA hrs (by decide) i hi]
  exact hs1 _ fun hw => (lim_frame h h0 (o := 296) (n := 8) (by decide) (by decide) hw).2 (Runtime.inRange_add hi)

/-- **`commit_keeping` from its start to `transform`'s first call**: from `CommitPre` at directive 3267, under the
contracts of the callees before the windows, a stop or `transform`'s entry for the first window. -/
theorem first_call (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) :
    Eventually (step1 Host.exe)
      (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have stop : ∀ s, AtStop s → Eventually (step1 Host.exe)
      (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) ∨ AtStop s) s :=
    fun s hs => .done _ (.inr hs)
  have hJ : JStart rt σ0 T pool wp cell lanes sc m0 (firstJ cx σ0 T sc lanes m0 msg) := fun pin σ d hps =>
    ⟨rfl, jStart (fun _ _ _ hps => keepModel_start h hS hcx hps) pin σ d hps⟩
  -- `cP` to the call, through `malloc` and the pins
  have rP : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
      (PP rt σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe)
        (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) ∨ AtStop s) st :=
      fun g st hA => by
    refine (cP_step hp h hSa hmal hA).bind fun s hs => hs.elim (fun ⟨_, hM⟩ => ?_) (stop s)
    refine (cM_step hp h hS hJ hM).bind fun s hs => hs.elim (fun ⟨pin, hps, g, hL⟩ => ?_) (stop s)
    have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
    obtain ⟨-, -, -, -, -, r9, rsp⟩ := wL_regs
    refine At2.walk (cuts := cuts) (jt := jt) hp hL wL ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    obtain ⟨-, -, -, -, -, -, -, -, hw0, hwb, σ, lines, ev, tb, -, -, -, -, -, hi, -⟩ := hL.p
    exact .done _ (.inl ⟨pin, hps, hpc.1, rsp_frag hL hrs hm rsp, reg_frame hL hrs hm r9 rfl, g, s, hL, by omega, hm⟩)
  -- `cS` to `cP`: the shape and the plan
  have rS : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe)
        (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) ∨ AtStop s) st :=
      fun g st hA => by
    refine (cS_step hp h hS hA).bind fun s hs => hs.elim (fun ⟨_, hQ⟩ => ?_) (stop s)
    refine (cQ_step hp h hS hQ).bind fun s hs => ?_
    rcases hs with ⟨_, hR⟩ | ⟨_, hP⟩ | hs
    · refine (cR_step hp h hS hR).bind fun s hs => ?_
      rcases hs with ⟨_, hD⟩ | ⟨_, hP⟩ | hs
      · exact (cD_step hp h hS hD).bind fun s hs => hs.elim (fun ⟨_, hP⟩ => rP _ _ hP) (stop s)
      · exact rP _ _ hP
      · exact stop s hs
    · exact rP _ _ hP
    · exact stop s hs
  -- the start, `new` and `standard`
  have hA0 := (start_at (k := k) h hS (Out := OutK S σ0 pool wp T sc m0) (H := fun _ _ => False) (P := P0 m0)
    (fun _ hp => hp.2) rfl).toRel (rel := rtRel σ0.own)
  refine c0_step hp hA0 (fun s hs => .inr hs) fun st1 hm hpc hret => ?_
  refine (new_call h hSn hnew hA0 hm hpc hret).bind fun s hs => hs.elim (fun hN => ?_) (stop s)
  refine cN_step hp hN fun st2 hm2 hpc2 hret2 => ?_
  exact (std_call h hSd hstd hN hm2 hpc2 hret2).bind fun s hs => hs.elim (rS _ _) (stop s)

/-- **`readJob`'s invariant at `transform`'s first call**: from `CommitPre` at directive 3267 and `ReadStart` there,
under the contracts of the callees before the windows, the machine reaches a stop, or `transform`'s entry for the first
window with the invariant of the job with the read bytes, for every place `a` of the model's flags. -/
theorem first_transform_inv (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadStart S σ0 T pool wp sc m0)
    (hcx : KeepCtx cx T lanes m0 msg) {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes)
    (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd) (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s ∧
        ∀ a, (readJob cx σ0 T sc lanes m0 msg pin a).Inv s.data.dmem) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (first_call hp h hcx hSn hnew hSd hstd hSa hmal).mono fun _ =>
    Or.imp_left fun ⟨pin, hs⟩ => ⟨pin, hs, first_inv h (by omega) hR hs⟩

end

end

#guard_axioms read_byte
#guard_axioms readInv_frag
#guard_axioms first_inv
#guard_axioms first_call
#guard_axioms first_transform_inv

end ProverAsm.Commit.X64.Keep
