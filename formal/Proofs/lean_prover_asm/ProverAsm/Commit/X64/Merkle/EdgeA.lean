module

public import ProverAsm.Commit.X64.Merkle.EdgeM
public meta import ProverAsm.Commit.X64.Merkle.EdgeM
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cA`

After `malloc` of the nodes: its failure (`handle_error`, 299), the asserts on the word counts
(`panic_fmt`, 288), then with no zero block the leaf hasher written (`Staged` or `Direct`) and `cM`,
else the first `keccak_f` on the zeroed state and `cK`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.Room
open ProverAsm.Model.Merkle ProverX64V3Clmul.Commit.MerkleBuilderNew
open ProverAsm.Statement.Transcript (lanesBytes)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wA := run code (jumpTable code) cuts cA.i cA.S

@[expose] public section

/-- The ghosts of `cK` from `cA`: the calls left and the zero blocks, the row's and the leaf's bytes. -/
def σKA : List (Nat × Sym) := [(26, zbS diffS), (27, zbS diffS), (28, shl3S (.var 3)), (29, shl3S (.var 8))]

end

public section

theorem lanesBytes_zero : lanesBytes (Vector.replicate 25 0) = List.replicate 200 0 := by decide

theorem stateBytes_zero : stateBytes (zeroPrefix LeanVM.Semantics.keccakF1600 0) = List.replicate 200 0 :=
  lanesBytes_zero

variable [Host] {k : Nat} {R : Nat → Runtime} {F : Prop} {G : Label → MachineState → Prop} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat} [hFr : Fact (F → Host.refuses)]

/-- The word counts at a cut. -/
theorem words_of {rt : Runtime} (hpre : NewPre rt S σ0 nl rw dw lw m0) {c : Cut2} {P : (Nat → BitVec 64) →
    MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) c P g st (rtRel σ0.own)) : Words (c.envAt k g st.data) rw dw
      lw := by
  obtain ⟨-, hr, hd, hl, h1, h2, h3⟩ := NewPre.args hpre
  exact ⟨(congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hd, (congrArg BitVec.toNat (hA.fixed.regs .rdx)).trans hr,
    (congrArg BitVec.toNat (hA.fixed.regs .r8)).trans hl, h2, h1, h3⟩

theorem region0 {c : Cut2} (hc0 : c.rs = rs0) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (g 17, 616) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, hc0]
  rfl

/-- **At the first call of `keccak_f`**: it returns to directive 83, and its argument is the zeroed state in the frame. -/
@[expose] def KeccakAt (k : Nat) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ProverAsm.Statement.Keccak.keccakFSym ∧ retOf st.data = Host.addrOf (k + 83) ∧
    reg st.data .rdi = rspOf st.data + 136#64 ∧ ProverAsm.Statement.Keccak.KeccakFPre st.data ∧
    BytesAt st.data.dmem (reg st.data .rdi) (List.replicate 200 0)

/-- **From `cA`**: a stop entry; with no zero block a step of the run; or the first call of `keccak_f` (`KeccakAt`), and from there, with its
contract, a step of the run. -/
theorem step1_call (hp : Placed code k) {g : Nat → BitVec 64} (hpre : NewPre (R (left nl 1 g)) S σ0 nl rw dw lw m0)
    (hS : 608 + Sc Srt ≤ S) {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cA (fact (R (left nl 1 g)) F σ0 m0 nl rw dw lw 1)
      g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (AtStop st' ∧ NewStop F nl rw dw lw st') ∨
      (zbOf dw lw = 0 ∧ Next k R F G S Srt lanes σ0 m0 nl rw dw lw 1 g st.data st') ∨
      (KeccakAt k st' ∧ (ProverAsm.Statement.Keccak.KeccakFSpec →
        Eventually (step1 Host.exe) (Next k R F G S Srt lanes σ0 m0 nl rw dw lw 1 g st.data) st'))) st := by
  obtain ⟨σr, hcm, hn0⟩ := hA.p
  have hW := words_of hpre hA
  obtain ⟨hd8, hr8, hl8⟩ := hW.shl
  have h0 : (cA.envAt k g st.data).regions[0]? = some (g 17, 616) := region0 rfl
  have hmu : ∀ j' g' d', μ j' g' d' < μ 1 g st.data → ∀ st' : MachineState,
      At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) (node j') (fact (R (left nl j' g')) (NullAt G k j' st'.data) σ0 m0 nl rw dw lw j')
        g' st' (rtRel σ0.own) →
      st'.data = d' → Next k R F G S Srt lanes σ0 m0 nl rw dw lw 1 g st.data st' :=
    fun j' g' d' hlt st' h hd => .inr ⟨j', g', h, hd ▸ hlt⟩
  refine At2.walk hp hA wA ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- the nodes' `malloc` failed
    rintro st' ⟨hm, hc, hpc⟩
    have h25 : g 25 = 0 := by
      have h : (cA.envAt k g st.data).vars 25 = 0#64 := by
        have := hc.1
        simpa [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] using this
      exact h
    have hF : F := (hn0.resolve_right fun h => h.ne h25).2
    exact (fail_leaf_of hp wS299 wS_rdi.1 hA h0 (by decide) hm (by decide +kernel) (c := 1)
      (by decide +kernel) (by decide) (hFr.out hF) hpc).mono fun _ h => .inl ⟨h.atStop, .inl ⟨hF, h⟩⟩
  · rintro st' ⟨hm, hc, hpc⟩
    refine (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS288 (by simp [stopEntries])).mono fun _ h =>
      .inl ⟨h, .inr fun ha => ?_⟩
    have h : c5S.eval (cA.envAt k g st.data) = true := hc.1
    rw [(args_pass hW ha.2.1).1] at h
    exact absurd h (by decide)
  · rintro st' ⟨hm, hc, hpc⟩
    refine (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS288 (by simp [stopEntries])).mono fun _ h =>
      .inl ⟨h, .inr fun ha => ?_⟩
    have h : c4S.eval (cA.envAt k g st.data) = true := hc.1
    rw [(args_pass hW ha.2.1).2] at h
    exact absurd h (by decide)
  · rintro st' ⟨hm, hc, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS288 (by simp [stopEntries])).mono fun _ h =>
      .inl ⟨h, .inr fun ha => tile_lt (img_val hW ha.2.1) hc.1 ha.2.2⟩
  · -- no zero block, `Staged`
    rintro st' ⟨hm, hc, hpc⟩
    have ha := args_of hW hc.2.2.2.2.1 hc.2.2.2.1
    obtain ⟨hz, hdiff⟩ := zb_val hW ha
    have hc3 : (diffS.eval (cA.envAt k g st.data)).toNat < 136 := by
      have : c3S.eval (cA.envAt k g st.data) = true := hc.2.2.1
      simp only [c3S, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at this
      exact this
    have hzb : zbOf dw lw = 0 := by unfold zbOf; omega
    have himg := img_val hW ha
    have hne : (hasher rw dw lw).image ≠ 8 * rw := by
      have : c2S.eval (cA.envAt k g st.data) = true := hc.2.1
      simp only [c2S, SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
      intro h
      apply this
      apply BitVec.eq_of_toNat_eq
      rw [himg, hr8]
      simpa [hasher, LeafHasher.new, zbOf, LeanVM.Protocol.KeccakHash.rate, Nat.mul_comm] using h
    have hn : Nodes σ0 m0 nl σr g := hn0.resolve_left fun h => by
      have := hc.2.2.2.2.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      exact this h.1
    have hlh : LeafHasherAt st'.data.dmem (g 17 + BitVec.ofNat 64 336) (hasher rw dw lw) := by
      refine lh_of ?_ (fun h => absurd h hne) fun _ => ⟨?_, ?_, ?_⟩
      · rw [addr_add]
        exact usize_write hm h0 (by decide) (v := shl3S (.var 3)) (by decide +kernel) hr8
      · exact usize_write hm h0 (by decide) (v := .lit 1) (by decide +kernel) rfl
      · rw [addr_add]
        refine usize_write hm h0 (by decide) (v := imgS (shl3S (.var 8)) (zbS diffS)) (by decide +kernel) ?_
        rw [himg]
        simp [hasher, LeafHasher.new, zbOf, LeanVM.Protocol.KeccakHash.rate, Nat.mul_comm]
      · rw [addr_add, hzb, stateBytes_zero]
        exact zeros_write hm h0 (by decide) (by decide +kernel)
    exact .done _ (.inr (.inl ⟨hzb, hmu 3 _ _ (by have := W_big; simp only [μ, phase]; simp; omega) st'
      (edge_toM hpre hS (c := cA) rfl rfl hA hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hcm hn ha hlh) rfl⟩))
  · -- no zero block, `Direct`
    rintro st' ⟨hm, hc, hpc⟩
    have ha := args_of hW hc.2.2.2.1 hc.2.2.1
    obtain ⟨hz, hdiff⟩ := zb_val hW ha
    have hc3 : (diffS.eval (cA.envAt k g st.data)).toNat < 136 := by
      have : c3S.eval (cA.envAt k g st.data) = true := hc.2.1
      simp only [c3S, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at this
      exact this
    have hzb : zbOf dw lw = 0 := by unfold zbOf; omega
    have himg := img_val hW ha
    have heq : (hasher rw dw lw).image = 8 * rw := by
      have : c2S.eval (cA.envAt k g st.data) = false := hc.1
      simp only [c2S, SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [himg, hr8] at this
      simpa [hasher, LeafHasher.new, zbOf, LeanVM.Protocol.KeccakHash.rate, Nat.mul_comm] using this
    have hn : Nodes σ0 m0 nl σr g := hn0.resolve_left fun h => by
      have := hc.2.2.2.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      exact this h.1
    have hlh : LeafHasherAt st'.data.dmem (g 17 + BitVec.ofNat 64 336) (hasher rw dw lw) := by
      refine lh_of ?_ (fun _ => ⟨?_, ?_⟩) fun h => absurd heq h
      · rw [addr_add]
        exact usize_write hm h0 (by decide) (v := shl3S (.var 3)) (by decide +kernel) hr8
      · exact usize_write hm h0 (by decide) (v := .lit 0) (by decide +kernel) rfl
      · rw [addr_add, hzb, stateBytes_zero]
        exact zeros_write hm h0 (by decide) (by decide +kernel)
    exact .done _ (.inr (.inl ⟨hzb, hmu 3 _ _ (by have := W_big; simp only [μ, phase]; simp; omega) st'
      (edge_toM hpre hS (c := cA) rfl rfl hA hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hcm hn ha hlh) rfl⟩))
  · -- the first `keccak_f`
    rintro st1 ⟨hm, hc, hpc⟩
    have ha := args_of hW hc.2.2.1 hc.2.1
    obtain ⟨hz, hdiff⟩ := zb_val hW ha
    have hc3 : 136 ≤ (diffS.eval (cA.envAt k g st.data)).toNat := by
      have : c3S.eval (cA.envAt k g st.data) = false := hc.1
      simp only [c3S, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not] at this
      have h136 : (Sym.eval (cA.envAt k g st.data) (.lit 136)).toNat = 136 := rfl
      omega
    have hzb : 1 ≤ zbOf dw lw := by unfold zbOf; omega
    have hn : Nodes σ0 m0 nl σr g := hn0.resolve_left fun h => by
      have := hc.2.2.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      exact this h.1
    have hst : BytesAt st1.data.dmem (g 17 + BitVec.ofNat 64 136) (lanesBytes (Vector.replicate 25 0)) := by
      rw [lanesBytes_zero]
      exact zeros_write hm h0 (by decide) (by decide +kernel)
    obtain ⟨hPc, hrsp, hrdi, -⟩ := keccak_at hpre hS (c := cA) rfl rfl hA hm (by decide +kernel) (by decide +kernel) (by decide +kernel) hcm.df
    refine .done _ (.inr (.inr ⟨⟨hpc.1, hpc.2, by rw [hrdi, hrsp], hPc, by rw [hrdi, ← lanesBytes_zero]; exact hst⟩, fun hkf => ?_⟩))
    refine (keccak_call hpre hS hkf (c := cA) rfl rfl rfl hA hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (σ := σKA) (by decide +kernel) (by decide +kernel) hcm.rtf hcm.df hst
      (P' := fact (R (left nl 1 g)) F σ0 m0 nl rw dw lw 2) fun d2 hf hdf2 hby => ?_).mono fun st2 h =>
        hmu 2 _ _ ?_ st2 h rfl
    · refine ⟨σr, ⟨hf, hdf2, hcm.pow, hcm.cut, hcm.len⟩, ⟨hn.ne, hn.al, hn.blk⟩, ⟨ha, hz, hr8, hl8, ?_, ?_, ?_⟩⟩
      · show 1 ≤ ((zbS diffS).eval _).toNat
        rw [hz]; exact hzb
      · show ((zbS diffS).eval _).toNat ≤ _
        rw [hz]
      · show BytesAt _ (g 17 + _) (lanesBytes (zeroPrefix _ (zbOf dw lw - ((zbS diffS).eval _).toNat + 1)))
        rw [hz, Nat.sub_self]
        exact hby
    · have := W_big
      have := (Sym.eval (cA.envAt k g st.data) (zbS diffS)).isLt
      show μ 2 (gC σKA [] [] _ st2.data) st2.data < μ 1 g st.data
      simp only [μ, phase]
      simp
      show 5 * W + ((zbS diffS).eval _).toNat < 6 * W
      omega

/-- **From `cA`**: a stop entry, `cM` or `cK`. -/
theorem step1 (hp : Placed code k) {g : Nat → BitVec 64} (hpre : NewPre (R (left nl 1 g)) S σ0 nl rw dw lw m0)
    (hS : 608 + Sc Srt ≤ S) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cA (fact (R (left nl 1 g)) F σ0 m0 nl rw dw lw 1)
      g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Next k R F G S Srt lanes σ0 m0 nl rw dw lw 1 g st.data) st :=
  (step1_call hp hpre hS hA).bind fun _ h => h.elim (fun h => .done _ (.inl (.inr h)))
    fun h => h.elim (fun h => .done _ h.2) fun h => h.2 hkf

end

end ProverAsm.Commit.X64.Merkle
