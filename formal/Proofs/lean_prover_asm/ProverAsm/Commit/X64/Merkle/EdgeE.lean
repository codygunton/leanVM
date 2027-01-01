module

public import ProverAsm.Commit.X64.Merkle.Gen
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import ProverAsm.Commit.X64.Merkle.Gen
public meta import ProverAsm.Commit.X64.Merkle.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from its entry

The entry's walk: the asserts on `num_leaves` (a power of two, `panic_fmt` at 280; the capacity,
`capacity_overflow` at 30), the branch to the dangling buffer the run never takes (45: the nodes' bytes are
not zero), and `malloc` of the nodes, to `cA`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Commit.MerkleBuilderNew

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

public section

theorem bytesZ_eval [Kraken.Labels] {env : Env} (h : bytesZ.eval env = true) : (bytesS.eval env).toNat = 0 := by
  simp only [bytesZ, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  simpa using this

variable [Host] {k : Nat} {R : Nat → Runtime} {F : Prop} {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- The ghosts of `cA` from the entry: the cut, the nodes' length and bytes. -/
@[expose] def σA : List (Nat × Sym) := [(22, cutS), (23, lenS), (24, bytesS)]

/-- **From the entry**: a stop entry, or `cA`. -/
theorem step0_cA (hp : Placed code k) {g : Nat → BitVec 64} (hpre : NewPre (R (left nl 0 g)) S σ0 nl rw dw lw m0)
    (hS : 608 + Sc Srt ≤ S)
    (hR : RoomsVia R G Stp Srt) {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) entry (fact (R (left nl 0 g)) F σ0 m0 nl rw dw lw 0)
      g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ((AtStop st' ∧ NewStop F nl rw dw lw st') ∨
      ∃ g', At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cA (fact (R (left nl 1 g')) (NullAt G k 1 st'.data) σ0 m0 nl rw dw lw 1) g' st'
        (rtRel σ0.own)) ∨ Stp st') st := by
  obtain ⟨hnl, -⟩ := NewPre.args hpre
  have hN : (entry.envAt k g st.data).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hgot := gotG_of hA rfl rfl
  refine At2.walk hp hA wE ⟨trivial, trivial, rfl, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm, hc, hpc⟩
    refine (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS280 (by simp [stopEntries])).mono fun _ h =>
      .inl (.inl ⟨h, .inr fun ha => ?_⟩)
    obtain ⟨kk, hpow, h62⟩ := ha.1
    have h : notPow2.eval (entry.envAt k g st.data) = true := hc.1
    rw [(conds_pow hN h62 (hnl.trans hpow)).2] at h
    exact absurd h (by decide)
  · rintro st' ⟨hm, hc, hpc⟩
    obtain ⟨kk, -, -, -, hbytes, hpos, -⟩ := condsEA hN hc.2.1 hc.2.2.1
    have := bytesZ_eval hc.1
    omega
  · rintro st1 ⟨hm, hc, hpc⟩
    obtain ⟨kk, hpow, h62, hlen, hbytes, hpos, hlt⟩ := condsEA hN hc.2.1 hc.2.2.1
    rw [hnl] at hpow hlen hbytes hpos hlt
    have hbase : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := by
      rw [rspOf, hm.regs .rsp (.ptr 0 0) (by decide +kernel)]
      show (entry.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (b := g 17) (n := 616) rfl, hbase]
      exact BitVec.add_zero _
    have hk : KeptOff σ0.own m0.dmem st1.data.dmem := hA.kept.off.trans_kept (hm.kept_ro hA.wf)
    have hreg := regs_rs0 hpre hS hA.fixed hgot (c := entry) rfl σ0
    have hrtf1 : RtF (R (left nl 0 g)) σ0 m0 σ0 st1.data.dmem :=
      rtf_walk hA.p.1 hA.wf hm (lim := [(0, 0, 608)]) (by decide +kernel)
        (fun q hq b sz hb => by
          simp only [List.mem_singleton] at hq
          subst hq
          have : (some (g 17, 616) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          rw [← this.2]
          decide) hreg (notGot_frame hpre (by omega) hA.fixed (.inl rfl))
    have hdf1 : st1.data.df = false := hm.df.trans hA.p.2
    have hrdi : st1.data.regs.get64 .rdi = bytesS.eval (entry.envAt k g st.data) := hm.regs .rdi bytesS (by decide +kernel)
    have hspec :=
      hR.malloc (32 * lenOf nl) (blockRoom (16 * (kOf nl + 1)) + restRoom nl 0) (by omega) σ0
    have hn : (reg st1.data .rdi).toNat = 32 * lenOf nl := by
      rw [show reg st1.data .rdi = _ from hrdi, hbytes]
    have hw : Weaker (R (left nl 0 g)) (R (left nl 1 g)) := hR.weak (Nat.le_add_left _ _)
    have hPc := (⟨rtPre_call hpre hS hrsp hk hrtf1, hn, ProverAsm.Runtime.CallRule.of_sub hpre.2.2.1 hrsp (by decide) hdf1⟩ :
      RtPre (R (left nl 0 g)) Srt σ0 st1.data ∧ (reg st1.data .rdi).toNat = 32 * lenOf nl ∧ CallRule st1.data)
    have hcall := At2.callS (Stp := Stp) (B := cA) (σ := σA) (res := [(.rax, 25)]) (resM := []) (p := 6)
      (lim := [(0, 0, 608)]) (clim := []) (cp := []) (H' := Hp Srt σ0 m0)
      (P' := fun g' d => fact (R (left nl 1 g)) (NullAt G k 1 d) σ0 m0 nl rw dw lw 1 g' d)
      (Rc := fun a => σ0.own a ∨ scratch st1.data Srt a ∨ (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone)
      hA hm hpc hspec hPc rfl (by decide +kernel)
    refine Eventually.mono (hcall ?_) fun st2 h => h.elim (fun h => .inl (.inr ⟨gC σA [(.rax, 25)] [] (entry.envAt k g st.data) st2.data,
      at2_same h fun h => h⟩)) .inr
    · rintro st2 ⟨⟨⟨σ', hal⟩, hfull⟩, hdf2⟩
      rw [hpc.2] at hfull
      replace hrtf1 := hrtf1.weak hw
      replace hpre := hpre.weak hw
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      · exact callEff_rt hpre hS hal.1 hk hrtf1 hrsp
          (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi)) hreg
      · intro c hc; cases hc
      · exact fresh2_none (by decide)
      · intro q hq; cases hq
      · intro q hq; cases hq
      · intro a h
        rcases h with h | h
        · exact .inl (covered_all (gC_gok _ _ _ _ _) (by decide +kernel) h)
        · exact .inr (.inl h)
      have hcm : ∀ σ'', RtF (R (left nl 1 g)) σ0 m0 σ'' st2.data.dmem →
          Cm (R (left nl 1 g)) σ0 m0 nl σ'' (gC σA [(.rax, 25)] [] (entry.envAt k g st.data) st2.data) st2.data :=
        fun σ'' hf => ⟨hf, hdf2, ⟨kk, hpow, h62⟩,
          by show (cutS.eval _).toNat = _; rw [cutS_eval hN, hnl],
          by show (lenS.eval _).toNat = _; rw [hlen]⟩
      rcases hal.2 with ⟨h0, hlive⟩ | ⟨hne, hH, halign, hlive⟩
      · exact ⟨σ', hcm σ' (rtF_post hrtf1 hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_eq hlive) (new_eq hlive)),
          .inl ⟨h0, hfull h0⟩⟩
      · have hblk := blk_alloc hrtf1 hk hH (by omega) hlive
        exact ⟨σ', hcm σ' (rtF_post hrtf1 hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_cons hlive) (new_cons hlive hblk)),
          .inr ⟨hne, halign 4 (by decide) (by omega), hblk⟩⟩
  · rintro st' ⟨hm, hc, hpc⟩
    refine (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS30 (by simp [stopEntries])).mono fun _ h =>
      .inl (.inl ⟨h, .inr fun ha => ?_⟩)
    obtain ⟨kk, hpow, h62⟩ := ha.1
    have h : capOk.eval (entry.envAt k g st.data) = false := hc.1
    rw [(conds_pow hN h62 (hnl.trans hpow)).1] at h
    exact absurd h (by decide)

/-- **From the entry**, a step of the run (`Next`). -/
theorem step0 (hp : Placed code k) {g : Nat → BitVec 64} (hpre : NewPre (R (left nl 0 g)) S σ0 nl rw dw lw m0)
    (hS : 608 + Sc Srt ≤ S)
    (hR : RoomsVia R G Stp Srt) {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) entry (fact (R (left nl 0 g)) F σ0 m0 nl rw dw lw 0)
      g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun s => Next k R F G S Srt lanes σ0 m0 nl rw dw lw 0 g st.data s ∨ Stp s) st := by
  refine (step0_cA hp hpre hS hR hA).mono fun _ h => ?_
  rcases h with (h | ⟨g', h⟩) | h
  · exact .inl (.inl (.inr h))
  · refine .inl (.inr ⟨1, g', h, ?_⟩)
    have := W_big
    simp only [μ, phase]
    simp
    omega
  · exact .inr h

end

end ProverAsm.Commit.X64.Merkle
