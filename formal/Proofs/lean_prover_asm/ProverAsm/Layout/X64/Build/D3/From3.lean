module

public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverAsm.Contract.Sort.Hole
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Layout.X64.Build.Disp.Taken
public import ProverAsm.Layout.X64.Build.D3.Site
public import ProverAsm.Layout.X64.Build.D2.Site

/-!
# From S3's end to D3's start (x86-64)

`at3_of`: the cut at 1856 with S3's facts (`PD`) is the state that D3's site starts from (`At3`).
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

set_option Elab.async false

/-- **The padding `Vec` at S3's end**: none (its capacity's word `-1`), or `PadAt` with its pointer for D3 (ghost 209)
and in R13 (ghost 211). -/
@[expose] public def Pad3 [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs)
    (L : Nat) (g : Nat → BitVec 64) : RtState → BufAddrs → Bufs → MachineData → Prop := fun σ ba b d ↦
  ¬ Past3 a L ∧ g 206 = BitVec.allOnes 64 ∨
    Past3 a L ∧ (g 209 = g 207 ∧ g 211 = g 207) ∧ PadAt σ0 T sc m0 g σ ba b d

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

/-- **S3's end is D3's start**, with the witness's buffers at the same runtime state `σ`. -/
theorem at3_of (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c1856 (PD cold rt S σ0 T pool wp cell sc a cd tb m0) g st) :
    ∃ L σ, RowsAt a L g ∧
      PV cold rt S σ0 T pool wp cell sc a cd tb m0 (fun σ' ba b d ↦ σ' = σ ∧ Pad3 σ0 T sc m0 a L g σ' ba b d) g st.data
          ∧
      D3.At3 cold cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦
        False) σ a.blocksBuf (g 204)
      (g 209)
      a.blocks.size L (g 208).toNat st := by
  obtain ⟨L, hR, hx⟩ := hA.p
  have hV : PV cold rt S σ0 T pool wp cell sc a cd tb m0 (Pad3 σ0 T sc m0 a L g) g st.data := by
    rcases hx with ⟨h0, h1, hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, -⟩ | ⟨h1, h0, hB, b, wins, w1, w2, w3, w4, σ,
        ba, P, hb, hp⟩
    · exact ⟨hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, .inl ⟨h1, h0⟩⟩
    · exact ⟨hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, .inr ⟨h0, h1, hp⟩⟩
  obtain ⟨hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, hp0⟩ := hV
  have hp : Past3 a L → g 209 = g 207 ∧ PadAt σ0 T sc m0 g σ ba b st.data := fun hx ↦
    hp0.elim (fun hy ↦ absurd hx hy.1) fun hy ↦ ⟨hy.2.1.1, hy.2.2⟩
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hs2 := (blocks_len h hB.base).2
  have p57 : 2 ^ L ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) hR.small
  have hqs : qkeccakSlots = 50 := qkeccakSlots_eq
  -- the frame's words
  have r0 : (c1856.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  have wd : ∀ {c : Nat} {v : Sym} {x : BitVec 64}, 8 ≤ c → (⟨0, c, 8, v⟩ : Write) ∈ c1856.words →
      v.eval (c1856.envAt cd g st.data) = x →
      WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 (c - 8)) 8 x.toNat := fun {c v x} hc hw hv ↦ by
    have := D1.word_at hA hw r0 hv
    rwa [Fragment.fragBase_add m0 hc] at this
  have hrsp : rspOf st.data = rspOf m0 := rsp_cut hA rfl rfl
  have h28 : g 28 = a.blocksBuf := by
    obtain ⟨-, -, -, -, hσ, -⟩ := hB.base
    obtain ⟨⟨cap, -, c2, -⟩, -⟩ := h.args.2.2.1.2.2.2 hL
    rw [hσ 28 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 28 = .load 2 8 8 from rfl]
    have : (Sym.load 2 8 8).eval (c0.envAt cd (startG (tb + addrOf inTaskDtpoffLabel) m0) m0) = _ :=
      ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c2)
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the column
  have hqm : (g 95, 8 * (g 94).toNat) ∈ blocksE g ba b := by
    have hsz : b.q.size = (g 94).toNat := split_size w1
    unfold blocksE BufAddrs.blocks
    rw [← hb.q, ← hsz]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ List.mem_cons_self))))
  have hwin := (split_win w1 5).2
  have hw3 : 50 * 2 ^ L ≤ (wins.getD 5 Win.empty).len := by rw [← hR.steps, ← hqs]; exact w3
  have hsz0 : (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat := by simp [bufs0]
  rw [hsz0] at hwin
  have h94 : 0 < 8 * (g 94).toNat := by have := Nat.two_pow_pos L; omega
  have hqf := hb.fresh _ hqm h94
  have hcolq : ∀ q, InRange (g 204) (8 * (50 * 2 ^ L)) q → InRange (g 95) (8 * (g 94).toNat) q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [w4, add_ofNat_add]
    exact inR _ (by omega)
  have hqn : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := hqf.2.2.2.1
  have hcn : NoWrap (g 204) (8 * (50 * 2 ^ L)) := by
    have := Nat.two_pow_pos L
    unfold NoWrap
    rw [w4, toNat_add_ofNat _ _ (by omega)]
    omega
  -- the inputs
  have hinT : ∀ q, InRange a.blocksBuf (200 * a.blocks.size) q → (a.blocksBuf, 200 * a.blocksCap) ∈ a.taken ∧
      InRange a.blocksBuf
    (200 * a.blocksCap) q :=
    fun q hq ↦ by
      obtain ⟨⟨cap, c1, c2, c3, c4, -⟩, -⟩ := h.args.2.2.1.2.2.2 hL
      have hcap := h.args.2.2.2.1 hL
      have e : cap = a.blocksCap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans
        (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
      have hlt : (q - a.blocksBuf).toNat < 200 * a.blocks.size := hq
      have h0 : a.blocksCap ≠ 0 := by omega
      exact ⟨by simp [BuildArgs.taken, h0], by show (q - a.blocksBuf).toNat < _; omega⟩
  have hcap : a.blocks.size ≤ a.blocksCap := by
    obtain ⟨⟨cap, c1, c2, c3, c4, -⟩, -⟩ := h.args.2.2.1.2.2.2 hL
    have hcap := h.args.2.2.2.1 hL
    have e : cap = a.blocksCap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans
      (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
    exact e ▸ c4
  have hinp : ∀ q, InRange a.blocksBuf (200 * a.blocks.size) q → InRegions a.taken q := fun q hq ↦
      ⟨_, (hinT q hq).1, (hinT q hq).2⟩
  refine ⟨L, σ, hR, ⟨hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, rfl, hp0⟩, ?_⟩
  exact
    { pc := hA.pc
      rsp := hrsp
      df := hB.base.1
      rax := by
        refine (hA.m.regs .rax (.ptr 0 312) rfl).trans ?_
        show (c1856.envAt cd g st.data).base 0 + BitVec.ofInt 64 312 = _
        rw [r0, show BitVec.ofInt 64 312 = BitVec.ofNat 64 312 from rfl, Fragment.fragBase_add m0 (by decide)]
      rbx := by
        rw [show reg st.data .rbx = g 213 from hA.m.regs .rbx (.var 213) rfl]
        exact ofNat_inj hR.blks (by omega)
      rbp := by
        rw [show reg st.data .rbp = g 212 from hA.m.regs .rbp (.var 212) rfl]
        exact ofNat_inj hR.rows (by omega)
      r12 := by
        rw [show reg st.data .r12 = g 29 from hA.m.regs .r12 (.var 29) rfl]
        exact ofNat_inj hR.n (by omega)
      r15 := by
        rw [show reg st.data .r15 = nBlk.eval (c1856.envAt cd g st.data) from hA.m.regs .r15 nBlk rfl]
        exact ofNat_inj (rows_eval (E := c1856.envAt cd g st.data) hR.n hs2 hR.log).2.2.2.2.1 (by omega)
      past := P
      taskW := wd (c := 136) (v := inTaskS) (by decide) (by decide +kernel) (by
        show BinOp.apply .add .W64 (g 23) _ = _
        rw [hB.tls]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl)
      clear := by
        have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
        have := hA.m.known ⟨4, 0, 1, .lit 0⟩ ((by decide +kernel : (⟨4, 0, 1, .lit 0⟩ : Write) ∈ c1856.words))
        refine wordAt_of_digits (by decide) fun i hi ↦ ?_
        have hb4 : (c1856.envAt cd g st.data).base 4 = g 56 := rfl
        have := this i hi
        rw [show (⟨4, 0, 1, .lit 0⟩ : Write).r = 4 from rfl, hb4, h56] at this
        obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
        exact this
      colW := wd (c := 1688) (v := .var 204) (by decide) (by decide +kernel) rfl
      inpW := wd (c := 920) (v := .var 28) (by decide) (by decide +kernel) h28
      depth := wd (c := 312) (v := .lit 12) (by decide) (by decide +kernel) rfl
      padW := wd (c := 856) (v := .var 209) (by decide) (by decide +kernel) rfl
      lenW := wd (c := 864) (v := .var 208) (by decide) (by decide +kernel) rfl
      nine := hR.nine
      colNoWrap := hcn
      colB := fun q hq ↦ by
        have hq' := hcolq q hq
        have hlo := looseF_own (sc := sc) (T := T) (fr := []) (hb.byte hqm hq').2.1
        exact ⟨JobByte.fresh h P hqf.1 (fun i hi ↦ fresh_ne h hqf h94 hi) hq' hlo, hlo⟩
      inpNoWrap := by
        unfold NoWrap
        by_cases hz : a.blocks.size = 0
        · rw [hz]; have := a.blocksBuf.isLt; omega
        · obtain ⟨hm, hin⟩ := hinT a.blocksBuf (by simp [InRange]; omega)
          have h1 := (h.rtPre.2.2.1.2.2 _ (taken_live h hm)).2.1
          unfold NoWrap at h1
          simp only at h1
          omega
      inpB := fun q hq ↦ by
        obtain ⟨hm, hin⟩ := hinT q hq
        obtain ⟨t1, t2, t3, t4, t5⟩ := taken_byte h hS8 (hinp q hq)
        have hlv : (a.blocksBuf, 200 * a.blocksCap) ∈ σ.live := by
          rcases P.live_or (taken_live h hm) with hx | hx | hx
          · obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
            exact absurd he.symm (taken_line h hm (List.mem_range.1 hi))
          · exact absurd hx List.not_mem_nil
          · exact hx
        refine ⟨JobByte.live P hlv (fun i hi ↦ taken_line h hm hi) hin (fun hx ↦ t1 hx) fun hs ↦ t2 ?_, fun hf ↦ t3 ?_,
            fun he ↦ t4 ?_, fun hc ↦
          t5 (hb.byte hqm (hcolq q hc)).2.1⟩
        · have h1 := h.rtPre.1.1
          unfold scratchRet
          rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
          omega
        · exact h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hf; omega)
        · rw [he]
          simp [InRange]
      padB := fun hpast ↦ by
        obtain ⟨e9, p1, ⟨p2, p3⟩, p4, p5, p6, p7, p8⟩ := hp hpast
        have hlen : (g 208).toNat = 25600 := ofNat_inj p4 (by decide)
        have hw : blockLanesWords 12 = 25600 := rfl
        rw [hw] at p2
        have hpn := (P.rt.1.2.1.2.2 _ p1).2.1
        unfold NoWrap at hpn
        simp only at hpn
        have hsub : ∀ q, InRange (g 209) (8 * (g 208).toNat) q → InRange (g 207) (8 * (g 206).toNat) q := fun q hq ↦ by
          have hq : (q - g 209).toNat < 8 * (g 208).toNat := hq
          rw [e9] at hq
          show (q - g 207).toNat < _
          omega
        refine ⟨hlen, by unfold NoWrap; rw [e9]; omega, ?_, fun q hq ↦
            ⟨JobByte.fresh h P p1 p5 (hsub q hq) (p6 _ (hsub q hq)), p6 _ (hsub q hq)⟩⟩
        refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by have := Nat.two_pow_pos L; omega) (by omega) fun i hi
            hin ↦ ?_
        exact p7 _ hqm _ (hcolq _ hin) (hsub _ (inR _ hi))
      padNe := fun hpast ↦ by
        obtain ⟨e9, p1, -⟩ := hp hpast
        exact e9 ▸ (P.rt.1.2.1.2.2 _ p1).2.2.1
      padIn := fun hpast s hs i hi ↦ by
        obtain ⟨e9, -, -, -, -, -, -, p8⟩ := hp hpast
        have hs : s < 50 := hs
        show WordAt st.data.dmem (g 209 + BitVec.ofNat 64 (8 * (512 * s + i))) 8 _
        rw [e9, Nat.mul_comm s 512]
        simp only [D3.env3]
        exact p8 (512 * s + i) (by show _ < 25600; omega) }

end

end

#guard_axioms ProverAsm.Layout.X64.Build.S3.at3_of

end ProverAsm.Layout.X64.Build.S3
