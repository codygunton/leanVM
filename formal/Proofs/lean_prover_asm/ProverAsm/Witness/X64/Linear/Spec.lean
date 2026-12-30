module

public import ProverAsm.Witness.X64.Linear.Store
public import ProverAsm.Witness.X64.Lanes.Call

/-!
# `positions::linear` meets its contract

`linear_in`, `linear_spec`: placed at `k`, `positions::linear::<[u64; 8], witness::xor>` meets `LinearSpecIn`, and so
`LinearSpec`.
From the entry with `LinearPre`: the entry (`entry_spec`), the first zeroing loop (`z1_spec`), `c`'s
loop (`c_spec`), the second zeroing loop (`z2_spec`), `d`'s loops (`d_spec`), the stores
(`store_spec`) and the return (`exit_spec`), where the pops restore RBX, R14, R15. `out` then holds
`linearSliced` of `a`'s bytes (`out_bytes`), and memory changed only in `out` and the 40984 bytes
below the entry's RSP.
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Keccak.WitnessXor
open ProverAsm.Witness.X64.Transpose (Keeps keeps_get)
open ProverAsm.Witness.X64.Tramp (bufOf)
open ProverAsm.Witness.X64.Tramp.Round (WordBytes load_of_wordBytes wordBytes_wordOf
  linearSliced_getElem? linearSliced_length)
open ProverAsm.Statement.Keccak (LinearSpec LinearPre LinearPost linearSym positionsBytes linearStack
  linearSliced)
open ProverAsm.Statement (stackOf)
open ProverAsm.Model.KeccakGkr.Witness (rhoPiSrc rhoPiSrc_lt dst_rhoPiSrc)

@[expose] public section

/-- **`linear`'s contract, its accesses confined**: from `LinearPre`, a run that reads only `LinRd` and writes only
`LinWr` of the
entry's state, to its return with `LinearPost`. -/
def LinearSpecIn [Host] : Prop :=
  ∀ m, LinearPre m → Eventually (step1Acc (LinRd m) (LinWr m) Host.exe)
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LinearPost m st.data) ⟨m, Kraken.label! linearSym⟩

/-- The return's environment: region 0 the frame, the pushes and the return address. -/
def xEnv [Kraken.Labels] (m0 d : MachineData) : Env := xT.env d [(frameOf m0, stackSize)] fun _ ↦ 0

end

public section

section
variable [Kraken.Labels] {m0 : MachineData}

/-- **`out`'s bytes are `linearSliced` of `a`'s** once the 1600 stores are done. -/
theorem out_bytes (hpre : Pre m0) {d : MachineData} (h : OutDone m0 1600 d) :
    BytesAt d.dmem (reg m0 .rsi) (linearSliced (bytesOf m0.dmem (reg m0 .rdi) positionsBytes)) := by
  have hmap : Mapped m0.dmem (reg m0 .rdi) 102400 := hpre.pre.2.2.2.1.1
  rw [show positionsBytes = 102400 from rfl]
  intro i hi
  rw [linearSliced_length] at hi
  have e := linearSliced_getElem? hmap (B := bOf m0) (fun _ _ ↦ rfl) (fun _ ↦ 0) (k := i / 8)
    (t := i % 8) (by omega) (Nat.mod_lt _ (by decide))
  rw [show 8 * (i / 8) + i % 8 = i by omega] at e
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp e
  rw [heq]
  -- Position `p`, word `w`: the store of `rhoPiSrc p` wrote it.
  have hp : i / 64 < 1600 := by omega
  have hsrc := @rhoPiSrc_lt (i / 64)
  have hw := h (rhoPiSrc (i / 64)) hsrc (i / 8 % 8) (Nat.mod_lt _ (by decide)) (i % 8)
    (Nat.mod_lt _ (by decide))
  rw [show i / 8 = 8 * (i / 64) + i / 8 % 8 by omega, linearB_eq _ _ hp (Nat.mod_lt _ (by decide))]
  rw [dstp, dst_rhoPiSrc hp, addr_add,
    show 8 * (8 * (i / 64) + i / 8 % 8) + i % 8 = i by omega] at hw
  rw [hw, outW, UInt64.toBitVec_xor]

end

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- **The return** (`212`): the pops restore RBX, R14, R15; to the return address, RSP 8 above the
entry's, with `LinearPost`. -/
theorem exit_spec (hp : Placed code k) (hpre : Pre m0) {d : MachineData} (hB : Base m0 d)
    (hout : OutDone m0 1600 d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      LinearPost m0 st.data) ⟨d, Host.addrOf (k + 212)⟩ := by
  obtain ⟨hbx, h14, h15, hrsp, hk, hmem⟩ := wX_facts
  have hF := hpre.top
  have hwf : (xEnv m0 d).WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨fun i hi ↦ hB.kept _ (hpre.map i hi), hF⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r
      · rcases r' with _ | r'
        · exact absurd rfl hne
        · simp at hb'
      · simp at hb)
  have hm0 : Match (xEnv m0 d) xT.S d :=
    Tpl.match_of (by simp [RegionsOk, xT, stackSize]) (fun p hp ↦ by
        simp only [xT, List.mem_singleton] at hp
        subst hp
        show rspOf d = frameOf m0 + BitVec.ofInt 64 0
        rw [hB.rsp]
        simp)
      (by simp [xT]) (by simp [xT]) (by simp [xT]) (by simp [xT]) (by simp [xT])
  -- A word of the frame's region at the return, as the walk loads it.
  have hload : ∀ {o : Nat} {x : BitVec 64}, WordBytes d.dmem (frameOf m0 + BitVec.ofNat 64 o) x →
      (xEnv m0 d).load 0 o 8 = x := fun hw ↦ load_of_wordBytes fun t ht ↦ by
    show d.dmem.get? (frameOf m0 + BitVec.ofNat 64 (_ + t)) = _
    rw [← addr_add]
    exact hw t ht
  -- The return address: the entry's word at RSP, kept.
  have hmapR : Mapped m0.dmem (rspOf m0) 8 := fun i hi ↦ by
    rw [frame_rsp0 hpre, addr_add]
    exact hpre.map _ (by omega)
  have hret : WordBytes d.dmem (frameOf m0 + BitVec.ofNat 64 40984)
      (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf m0.dmem (rspOf m0) 8)) := by
    rw [← frame_rsp0 hpre]
    refine wordBytes_keep hB.same (wordBytes_wordOf hmapR) fun t ht hW ↦ ?_
    rw [frame_rsp0 hpre, addr_add] at hW
    rcases hW with h | h
    · exact out_not_stack hpre (by omega) h
    · rw [inRange_iff (by unfold linearStack; omega), toNat_off hF (by omega)] at h
      unfold linearStack at h
      omega
  refine ProverAsm.Runtime.walk_thenIn hp wX hwf (.of ⟨ProverAsm.Runtime.rwIn (stack0_in
      (show stackSize ≤ 40992 by decide)), trivial⟩) ⟨trivial, trivial⟩ rfl hm0 ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ?_,
      trivial⟩
  have hs : SameOutside d.dmem s.data.dmem (fun _ ↦ False) :=
    (hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem])).mono
      fun p ⟨q, hq, _⟩ ↦ by cases hq
  have hkeep : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg s.data r = reg m0 r := fun r hr ↦
    (reg_of hm (keeps_get hk hr)).trans (hB.keep r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false]
      rcases hr with rfl | rfl | rfl <;> simp))
  refine ⟨?_, ?_, fun i hi ↦ ?_, ⟨⟨fun p hp ↦ ?_, fun r hr ↦ ?_, fun p hp ↦ ?_⟩, ?_⟩⟩
  · show s.pc = Int64.ofBitVec (word m0.dmem (rspOf m0))
    rw [hpc, Call.word_eq hmapR]
    show Int64.ofBitVec ((xEnv m0 d).load 0 40984 8) = _
    rw [hload hret]
  · show reg s.data .rsp = _
    rw [reg_of hm hrsp]
    show frameOf m0 + BitVec.ofInt 64 40992 = _
    rw [frame_rsp0 hpre, BitVec.add_assoc]
    rfl
  · rw [hs _ id]
    exact out_bytes hpre hout i hi
  · rw [hs _ id]
    exact hB.same p hp
  · show reg s.data r = reg m0 r
    cases r <;> simp [calleeSaved] at hr
    · rw [reg_of hm hbx]; exact hload hB.rbx
    · exact hkeep .rbp (by simp)
    · exact hkeep .r12 (by simp)
    · exact hkeep .r13 (by simp)
    · rw [reg_of hm h14]; exact hload hB.r14
    · rw [reg_of hm h15]; exact hload hB.r15
  · exact hm.kept_ro hwf p (hB.kept p hp)
  · exact hm.df.trans hB.df

/-- **`positions::linear::<[u64; 8], witness::xor>` meets its contract**, placed at `k`, its accesses confined. -/
theorem linear_in (hp : Placed code k) : LinearSpecIn := by
  intro m hpre
  have hP := pre_of hpre
  have hl : Kraken.label! linearSym = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl]
  refine (entry_spec hp hP).bindR fun ⟨d1, pc1⟩ ⟨hpc1, hB1, hrax1, hz1, hrdi1⟩ ↦ ?_
  simp only at hpc1
  subst hpc1
  refine (z1_spec hp hP hB1 hrax1 hz1 hrdi1).bindR fun ⟨d2, pc2⟩ ⟨hpc2, hc2⟩ ↦ ?_
  simp only at hpc2
  subst hpc2
  refine (c_spec hp hP hc2).bindR fun ⟨d3, pc3⟩ ⟨hpc3, hB3, hrax3, hz3, hrdi3, hc3⟩ ↦ ?_
  simp only at hpc3
  subst hpc3
  refine (z2_spec hp hP hB3 hrax3 hz3 hrdi3 hc3).bindR fun ⟨d4, pc4⟩ ⟨hpc4, hd4⟩ ↦ ?_
  simp only at hpc4
  subst hpc4
  refine (d_spec hp hP hd4).bindR fun ⟨d5, pc5⟩ ⟨hpc5, hh5⟩ ↦ ?_
  simp only at hpc5
  subst hpc5
  refine (store_spec hp hP hh5).bindR fun ⟨d6, pc6⟩ ⟨hpc6, hB6, hout6⟩ ↦ ?_
  simp only at hpc6
  subst hpc6
  exact exit_spec hp hP hB6 hout6

/-- **`positions::linear::<[u64; 8], witness::xor>` meets its contract**, placed at `k`. -/
theorem linear_spec (hp : Placed code k) : LinearSpec := fun m hpre ↦ (linear_in hp m hpre).step1

end

end

/-- info: 'ProverAsm.Witness.X64.Linear.linear_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linear_spec

end ProverAsm.Witness.X64.Linear
