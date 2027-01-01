module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Keep

/-!
# `mu_at`'s sums, run

`to_copy`: from `powers`' return (`AtSums`), the walk `wSums` to directive 51, where the frame
holds from 32 the sixteen sums, each three words whose `F192` is `Clmul.muAt s i` in `E`
(`AtCopy`). The walk's environment (`sumsEnv`): region 0 the frame, region 1 `powers`' buffer,
region 2 `RMFE`, read-only; its known words `powers`' length and `RMFE.emb` (`emb_byte`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.ProtocolMuAt

@[expose] public section

/-- **At the sums' end**, directive 51: `vals i j` limb `j` of instance `i`'s sum, at
`32 + 24 i + 8 j` in the frame. -/
structure AtCopy [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m0 : MachineData) (buf : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 51)
  rsp : rspOf st.data = fa m0 8
  df : st.data.df = false
  r14 : reg st.data .r14 = reg m0 .rdi
  rbx : reg st.data .rbx = buf
  regs : ∀ r ∈ untouched, reg st.data r = reg m0 r
  mid : Mid rt S σ m0 buf σc st.data
  sums : ∃ vals : Nat → Nat → BitVec 64,
    (∀ i < 16, ∀ j < 3, KeccakF.WordAt st.data.dmem (fa m0 (32 + 24 * i + 8 * j)) (vals i j)) ∧
    ∀ i < 16, (⟨vals i 0, vals i 1, vals i 2⟩ : F192).toE =
      ProverAsm.Model.KeccakGkr.Clmul.muAt s.toE i

/-- The sums walk's environment. -/
abbrev sumsEnv [Kraken.Labels] (m0 d : MachineData) (buf : BitVec 64) : Env :=
  { Env.ofMachine d [(base m0, frameBytes), (buf, 576), (addrOf rmfeLabel, rmfeBytes)] with
    roRegions := [1, 2] }

end

public section

theorem emb_byte : ∀ i < 16, ∀ t < 4, embBytes[4 * i + t]? =
    some (byteOf (BitVec.ofNat 64 (LeanVM.Protocol.Verifier.rmfeEmbed.getD i 0)) t) := by
  decide

theorem embBytes_length : embBytes.length = 64 := by decide

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 : MachineData}

theorem sums_wf (P : MuAtPre rt S σ s m0) {buf : BitVec 64} {σc : RtState} {d : MachineData}
    (M : Mid rt S σ m0 buf σc d) : (sumsEnv m0 d buf).WFRo := by
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  simp only [Tt, muFrame, powersFrame] at hT
  have hbl : (buf, 576) ∈ σc.live := by rw [M.live]; exact List.mem_cons_self
  obtain ⟨hbm, hbw, -, -⟩ := M.fr.2.2.1.2.2 _ hbl
  have hfnw : NoWrap (base m0) frameBytes := by
    unfold NoWrap frameBytes muFrame; rw [hb]; omega
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ ?_, hfnw⟩, ⟨hbm, hbw⟩,
    ⟨fun i hi ↦ M.fr.1 _ (fun h ↦ h.elim (P.rmfe.2.2.2 i hi) id) (P.rmfe.1 i hi), P.rmfe.2.1⟩, trivial⟩ ?_
  · rw [show base m0 + BitVec.ofNat 64 i = fa m0 i from rfl]
    have hs := fa_scratchRet P (o := i) (by unfold frameBytes muFrame at hi; omega)
    exact M.fr.1 _ (fun h ↦ h.elim (P.rt.2.2.2.1 _ hs) id) (stack_mapped P hs)
  · intro r r' b b' n n' hro hne h h'
    have hr0 : r = 0 := by
      match r, h with
      | 0, _ => rfl
      | 1, _ => simp at hro
      | 2, _ => simp at hro
      | _ + 3, h => simp at h
    subst hr0
    simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match r', h' with
    | 0, _ => exact absurd rfl hne
    | 1, h' =>
      simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine PolyEval.apart_of_notIn (by decide) (by decide) hfnw fun i hi h ↦ ?_
      exact stack_not_fresh P (fa_range_scratchRet P (o := 0) (n := frameBytes) (by decide)
        (by rw [fa_zero]; exact h)) (M.fresh i hi)
    | 2, h' =>
      simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have := area_apart_fa P P.rmfe (o := 0) (len := frameBytes) (by decide) (by decide)
      rwa [fa_zero] at this
    | _ + 3, h' => simp at h'

/-- The walk's state describes the machine at `powers`' return. -/
theorem match_sums {buf : BitVec 64} {σc : RtState} {d : MachineData}
    (M : Mid rt S σ m0 buf σc d) (hr : rspOf d = fa m0 8) : Match (sumsEnv m0 d buf) sumsS d :=
  { match_ofMachine_ro (m := d) (regions := [(base m0, frameBytes), (buf, 576),
        (addrOf rmfeLabel, rmfeBytes)]) (ro := [1, 2]) (sregions := [frameBytes, 576, rmfeBytes])
      (known := [(.rsp, .ptr 0 8)]) (labels := [(rmfeLabel, 2)]) (bounds := [])
      (aliases := [(.load 0 16 8, 1, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf d = base m0 + BitVec.ofInt 64 ((8 : Nat) : Int)
        rw [hr, BitVec.ofInt_natCast]; rfl, trivial⟩
      ⟨rfl, trivial⟩ trivial
      ⟨by
        show (sumsEnv m0 d buf).load 0 16 8 = buf + BitVec.ofInt 64 0
        rw [KeccakF.load_of_wordAt (show KeccakF.WordAt (sumsEnv m0 d buf).mem0
          ((sumsEnv m0 d buf).base 0 + BitVec.ofNat 64 16) buf from M.w16)]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ with
    known := by
      intro w hw i hi
      change w ∈ ⟨0, 24, 8, .lit 24⟩ :: embKnown at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · have := M.w24 i (by simpa using hi)
        simp only [List.getElem_map, List.getElem_range] at this
        show d.dmem.get? (base m0 + BitVec.ofNat 64 (24 + i)) = some (byteOf (BitVec.ofNat 64 24) i)
        rw [← PolyEval.add_ofNat_add']
        exact this
      · simp only [embKnown, List.mem_map, List.mem_range] at hw
        obtain ⟨j, hj, rfl⟩ := hw
        have hi4 : i < 4 := hi
        have := M.emb (4 * j + i) (by rw [embBytes_length]; omega)
        rw [show (2048#64 : BitVec 64) = BitVec.ofNat 64 2048 from rfl,
          PolyEval.add_ofNat_add'] at this
        show d.dmem.get? (addrOf rmfeLabel + BitVec.ofNat 64 (2048 + 4 * j + i)) = _
        rw [Nat.add_assoc, this]
        have he := emb_byte j hj i hi4
        rw [List.getElem?_eq_getElem (by rw [embBytes_length]; omega)] at he
        rw [he]
        rfl }

/-- A sum's write is in the sums' bytes. -/
theorem sums_written (P : MuAtPre rt S σ s m0) {buf : BitVec 64} {d : MachineData} {p : BitVec 64}
    (h : Written (sumsEnv m0 d buf) wSums.S0 p) : Safe S m0 p := by
  obtain ⟨w, hw, b, sz, hbs, h1, h2⟩ := h
  have hin := List.all_eq_true.mp sums_ok.1 w hw
  simp only [inSums, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
  obtain ⟨hr, ho1, ho2⟩ := hin
  rw [hr] at hbs
  simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbs
  obtain ⟨rfl, rfl⟩ := hbs
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  simp only [Tt, muFrame, powersFrame] at hT
  refine .inl ?_
  rw [inRange_iff (by rw [fa_toNat P (by omega)]; omega), fa_toNat P (by omega)]
  rw [hb] at h1 h2
  omega

/-- **The sums**: from `powers`' return to directive 51. -/
theorem to_copy (hp : Placed code k) (P : MuAtPre rt S σ s m0) {buf : BitVec 64}
    {σc : RtState} {st : MachineState} (A : AtSums k rt S σ s m0 buf σc st) {R : MachineState → Prop}
    (cont : ∀ st', AtCopy k rt S σ s m0 buf σc st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := sums_wf P A.mid
  refine (walk_df hp wSums hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) A.pc (match_sums A.mid A.rsp)).bind fun st' ⟨lf, hlf, hh, hdf'⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := hh
  obtain ⟨-, hfind, hrsp, hrbx, hr14⟩ := sums_ok
  have hso := (hm.sameOutside_ro hwf).mono fun p h ↦ sums_written P h
  have M' := A.mid.keep P (hm.kept_ro hwf) hso fun _ h ↦ h
  have hb0 : (sumsEnv m0 st.data buf).regions[0]? = some (base m0, frameBytes) := rfl
  -- The powers, `s^b`, by their limbs at region 1.
  choose pw hpw hpv using A.pw
  let pw' : Nat → F192 := fun b ↦ if h : b < 24 then pw b h else ⟨0, 0, 0⟩
  have hl : ∀ b < 24, ∀ j < 3, (Sym.load 1 (24 * b + 8 * j) 8).eval (sumsEnv m0 st.data buf) =
      limb (pw' b) j := by
    intro b hb j hj
    have he := hpw b hb
    simp only [pw', hb, ↓reduceDIte]
    have hbase : (sumsEnv m0 st.data buf).base 1 = buf := rfl
    match j, hj with
    | 0, _ =>
      exact KeccakF.load_of_wordAt (by rw [hbase, Nat.add_zero]; exact he.1)
    | 1, _ =>
      exact KeccakF.load_of_wordAt (by rw [hbase, ← PolyEval.add_ofNat_add']; exact he.2.1)
    | 2, _ =>
      exact KeccakF.load_of_wordAt (by rw [hbase, ← PolyEval.add_ofNat_add']; exact he.2.2)
  have hpv' : ∀ b < 24, (pw' b).toE = s.toE ^ b := fun b hb ↦ by
    simp only [pw', hb, ↓reduceDIte]; exact hpv b hb
  refine cont st' ⟨hpc, ?_, hdf'.trans A.df, ?_, ?_, fun r hr ↦ ?_, M',
    ⟨fun i j ↦ (sumS i j).eval (sumsEnv m0 st.data buf), fun i hi j hj ↦ ?_,
      fun i _ ↦ sum_toE hl hpv' i⟩⟩
  · rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show base m0 + BitVec.ofInt 64 ((8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]; rfl
  · exact (hm.regs .r14 _ hr14).trans A.r14
  · refine (hm.regs .rbx _ hrbx).trans ?_
    exact KeccakF.load_of_wordAt (show KeccakF.WordAt (sumsEnv m0 st.data buf).mem0
      ((sumsEnv m0 st.data buf).base 0 + BitVec.ofNat 64 16) buf from A.mid.w16)
  · exact (hm.regs r _ (keep_ok r hr).2.1).trans (A.regs r hr)
  · have := hm.bytesAt_write hb0 (o := 32 + 24 * i + 8 * j) (n := 8) (v := sumS i j) (by
      unfold frameBytes muFrame; omega) fun t ht ↦ by
        have h3 := List.all_eq_true.mp hfind i (List.mem_range.mpr hi)
        have h4 := List.all_eq_true.mp h3 j (List.mem_range.mpr hj)
        have h5 := List.all_eq_true.mp h4 t (List.mem_range.mpr ht)
        exact beq_iff_eq.mp h5
    exact this

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
