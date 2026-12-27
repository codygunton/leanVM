module

public import ProverAsm.Transcript.X64Tier.Init.Seed
public import ProverAsm.Heavy

/-!
# `ProverState::new` inlined into `cpu::prove_execution` meets its contract

`move_step`: from `duplex`'s return (`Mid`) the walk `wD` copies the 240 bytes of the state from `480(%rsp)` to the
`ProverState` at `960(%rsp)` and writes its two empty `Vec`s, up to the stop (3004).

**`init_spec`**: with `prove_execution`'s code placed at `k`, the fragment meets `InitSpec`; **`init_spec_placed`**:
with `duplex`'s code placed too, no callee's contract is left.
-/

namespace ProverAsm.Transcript.X64Tier.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt FragmentOrStop)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

section
variable [Host] {k : Nat} {S : Nat} {iv pi : Digest256} {m : MachineData}

/-- The state after `duplex` is the cut `cD`'s. -/
theorem cD_match (h : InitPre S iv pi m) {d : MachineData} (hd : Mid S iv pi m d) :
    Match (cD.envAt k (fixedG d 8) d) cD.S d := by
  refine Cut2.match_of (fun q hq => ?_) (fun w hw => by simp [cD] at hw) (fun q hq => by simp [cD] at hq)
    (fun q hq => by simp [cD] at hq) (fun q hq => by simp [cD] at hq) (fun q hq => ?_)
  · simp only [cD, savedR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf d = Fragment.fragBase d + BitVec.ofInt 64 8
      exact (BitVec.sub_add_cancel _ _).symm
    all_goals exact (fixedG_reg d 8 _).symm
  · simp only [cD, List.mem_singleton] at hq
    subst hq
    have hal := h.align
    have hnw := h.noWrap
    unfold NoWrap at hnw
    show ((Fragment.fragBase d + BitVec.ofInt 64 ((1224 : Nat) : Int)) &&&
      BitVec.ofNat 64 (16 - 1)).toNat < 1
    rw [BitVec.ofInt_natCast, frag_at d (by decide), BitVec.toNat_and,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, slotN (by rw [hd.rsp]; exact h.noWrap) (by decide), hd.rsp]
    omega

/-- **From `duplex`'s return to the stop.** -/
theorem move_step (hp : Placed code k) (hS : duplexStack + 8 ≤ S) (h : InitPre S iv pi m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2982)) (hd : Mid S iv pi m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3004) ∧ InitPost S iv pi m st'.data) st := by
  have hDS : duplexStack = 296 := rfl
  have h1 := h.stack.1
  have hnw := h.noWrap
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hreg : (cD.envAt k (fixedG st.data 8) st.data).regions = [(Fragment.fragBase m, 2896)] := by
    show [(Fragment.fragBase st.data, 2896)] = _
    unfold Fragment.fragBase
    rw [hd.rsp]
  have h0 : (cD.envAt k (fixedG st.data 8) st.data).regions[0]? = some (Fragment.fragBase m, 2896) := by rw [hreg]; rfl
  have hmap : Mapped st.data.dmem (Fragment.fragBase m) 2896 := fun i hi =>
    hd.saved.2 _ (frame_mapped h.stack (by omega) h.frame i hi)
  have hwf : (cD.envAt k (fixedG st.data 8) st.data).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩ <;> rw [hreg] at hr
    · match r, hr with
      | 0, hr => cases hr; unfold NoWrap at hnw; omega
    · match r, hr with
      | 0, hr => cases hr; exact hmap
    · rw [hreg] at hr'
      match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_then hp wD hwf ⟨trivial, trivial⟩ hpc (cD_match h hd)
    ⟨fun st' ⟨hm, _, hpc'⟩ => .done _ ⟨hpc', ?_⟩, trivial⟩
  obtain ⟨rsp, rbp, rsv⟩ := wD_regs
  have hk := hm.kept_ro hwf
  have hs : SameOutside st.data.dmem st'.data.dmem _ := hm.sameOutside_within hwf wD_writes
  have hW : ∀ a, InLim (cD.envAt k (fixedG st.data 8) st.data) [(0, 968, 1256)] a →
      (rspOf m).toNat + 960 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 1248 := fun a ha => by
    obtain ⟨q, hq, h3, h4⟩ := lim_addr h0 (by omega) (by decide) ha
    rw [List.mem_singleton] at hq
    subst hq
    simp only at h3 h4
    omega
  have hvec : ∀ w ∈ vecS, WordAt st'.data.dmem (frameAt m w.1) 8 w.2 := by
    intro w hw
    have hall : ∀ w ∈ vecS, w.1 + 8 ≤ 2888 ∧ w.2 < 2 ^ 64 := by decide
    have := wordAt_of_bytes (w := BitVec.ofNat 64 w.2) (d := st'.data.dmem) (a := frameAt m w.1) fun i hi => by
      rw [frame_add]
      exact slot_written h0 hm (hall w hw).1 (wD_vecs w hw) i hi
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hall w hw).2] at this
  have hv : ∀ o v, (o, v) ∈ vecS → ∀ {a : BitVec 64} {n : Nat}, a = frameAt m o → n = v →
      WordAt st'.data.dmem a 8 n := fun o v hw a n ha hn => by rw [ha, hn]; exact hvec (o, v) hw
  refine ⟨hm.df.trans hd.df, ?_, ⟨fun r hr => ?_, hd.saved.2.trans hk⟩, ?_, ?_, ?_, fun w hw => ?_,
    (hd.same.trans hs).mono fun a ha => ?_⟩
  · refine (hm.regs _ _ rsp).trans ?_
    show Fragment.fragBase st.data + BitVec.ofInt 64 8 = _
    rw [← hd.rsp]
    exact BitVec.sub_add_cancel _ _
  · refine Eq.trans ?_ (hd.saved.1 r hr)
    have hkeep : ∀ r : Reg64, (r, Sym.var r.idx) ∈ savedR → st'.data.regs.get64 r = st.data.regs.get64 r := fun r hq =>
      (hm.regs _ _ (rsv _ hq)).trans (fixedG_reg _ 8 r)
    match r, hr with
    | .rbx, _ => exact hkeep .rbx (by simp [savedR])
    | .r12, _ => exact hkeep .r12 (by simp [savedR])
    | .r13, _ => exact hkeep .r13 (by simp [savedR])
    | .r14, _ => exact hkeep .r14 (by simp [savedR])
    | .r15, _ => exact hkeep .r15 (by simp [savedR])
    | .rbp, _ => exact (hm.regs _ _ rbp).trans (fixedG_reg _ 8 .rbp)
  · -- the state's 240 bytes, word by word
    refine fsAt_move hd.fs fun j hj => ?_
    have hj' : j < 240 := hj
    have hr : j % 8 < 8 := Nat.mod_lt _ (by decide)
    have he : 960 + 8 * (j / 8) + j % 8 = 960 + j := by omega
    have hb := slot_written h0 hm (o := 960 + 8 * (j / 8)) (by omega) (wD_state (j / 8) (by omega)) (j % 8) hr
    rw [frame_add, ← he, hb]
    show some (byteOf ((cD.envAt k (fixedG st.data 8) st.data).load 0 (488 + 8 * (j / 8)) 8) (j % 8)) = _
    rw [byteOf_load hr (Nat.le_refl _), Env.base_eq h0, frag_at m (by omega), frame_add,
      show 488 + 8 * (j / 8) + j % 8 - 8 = 480 + j by omega]
    have hsome : (st.data.dmem.get? (frameAt m (480 + j))).isSome := by
      have := hmap (480 + j + 8) (by omega)
      rwa [frag_at m (by omega), show 480 + j + 8 - 8 = 480 + j by omega] at this
    show some ((st.data.dmem.get? (frameAt m (480 + j))).getD 0) = _
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    rw [hx]
    rfl
  · refine ⟨hv 1200 0 (by decide) (frame_add _ _ _) rfl, hv 1208 1 (by decide) ?_ rfl,
      hv 1216 0 (by decide) ?_ rfl, Nat.zero_le _⟩
    · rw [frame_add]; exact frame_add _ _ 8
    · rw [frame_add]; exact frame_add _ _ 16
  · refine ⟨hv 1224 0 (by decide) (frame_add _ _ _) rfl, hv 1232 8 (by decide) ?_ rfl,
      hv 1240 0 (by decide) ?_ rfl, Nat.zero_le _⟩
    · rw [frame_add]; exact frame_add _ _ 8
    · rw [frame_add]; exact frame_add _ _ 16
  · refine wordAt_of_bytes fun i hi => ?_
    have hall : ∀ w ∈ initWords pi m, w.1 + 8 ≤ 960 ∨ 1248 ≤ w.1 ∧ w.1 + 8 ≤ 2888 := by
      intro w hw
      simp only [initWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hall w hw
    have hN := slotN hnw (o := w.1 + i) (by omega)
    rw [frame_add, hs _ fun ha => ?_, hd.words w hw i hi]
    have := hW _ ha
    omega
  · rcases ha with ha | ha
    · exact ha
    · have := hW a ha
      exact .inr (inFrame hnw (o := 960) (n := 288) (by decide) (by omega) (by omega))

/-- **`ProverState::new` inlined into `prove_execution` meets its contract**, from directive 2950 to directive 3004 of
`prove_execution`'s code placed at `k`, given `duplex`'s contract on raw lanes. -/
theorem init_spec (hp : Placed code k) (S : Nat) :
    InitSpec S (Host.addrOf (k + 2950)) (Host.addrOf (k + 3004)) := by
  intro hS hD iv pi m h
  exact (seed_step hp hD hS h).bind fun st hst =>
    (move_step hp hS h hst.1 hst.2).mono fun _ hst' => .inl hst'

/-- **The same with `duplex`'s code placed**: from `InitPre` the run reaches the stop with `InitPost`, no callee's
contract left. The fragment never stops (`AtStop`). -/
theorem init_spec_placed (hp : Placed code k) {kd : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd) (hS : duplexStack + 8 ≤ S)
    (h : InitPre S iv pi m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 3004) ∧ InitPost S iv pi m st.data)
      ⟨m, Host.addrOf (k + 2950)⟩ :=
  (seed_step hp (Duplex.duplex_raw_spec hd) hS h).bind fun _ hst => move_step hp hS h hst.1 hst.2

#guard_axioms init_spec
#guard_axioms init_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.Init
