module

public import ProverAsm.Layout.X64.Build.FencesTail
public import ProverAsm.Layout.X64.Build.S3.Lanes

/-!
# S3, run (x86-64): from D2's end (1552) to D3's start (1856)

- `end_step`: from 1790, to D3's start with no padding, or by `block_lanes_into`. `padr_step`: from its return.
- `s3_run`: the segment, or a stop.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {Stp : MachineState → Prop} [PanicOk Stp a]

/-- **D3's start** with its facts, or a stop. -/
@[expose] def At1856 (Stp : MachineState → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, AtT cd m0 c1856 (PD cold rt S σ0 T pool wp cell sc a cd tb m0) g st) ∨ Stp st

/-- **D3's start** with `q` kept from the cut with ghosts `g0` and memory `d0`. -/
@[expose] def At1856K (Stp : MachineState → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (g0 : Nat → BitVec 64) (d0 : DataMem) (st : MachineState) : Prop :=
  (∃ g, AtT cd m0 c1856 (PD cold rt S σ0 T pool wp cell sc a cd tb m0) g st ∧ Kp g0 d0 g st.data.dmem) ∨ Stp st

omit [Host] in
theorem tgtE_cases {i : Nat} {t : Tgt} (h : tgtE i = some t) :
    i = 1829 ∧ t.e.call = some blockLanes ∨ i = 1856 ∧ t = { e := { B := c1856 } } := by
  unfold tgtE at h
  split at h
  · obtain rfl := Option.some.inj h; exact .inl ⟨rfl, rfl⟩
  · obtain rfl := Option.some.inj h; exact .inr ⟨rfl, rfl⟩
  · cases h

/-- **From `block_lanes_into`'s return** to D3's start. -/
theorem padr_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c1829 (PL cold rt S σ0 T pool wp cell sc a cd tb m0) g st) {g0 : Nat → BitVec 64} {d0 : DataMem}
    (hK : Kp g0 d0 g st.data.dmem) :
    Eventually (step1 Host.exe) (At1856K Stp cold rt S σ0 T pool wp cell sc a cd tb m0 g0 d0) st := by
  obtain ⟨L, hR, h215, hpast, hV⟩ := hA.p
  refine AtT.walkB hp hA padr_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  unfold chkQ at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨ho, hc⟩ := hc
  rcases hlf with ⟨i, hs, hi, -, hr⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l, hs, -⟩
  · have hpc := hl.2.2
    rw [hs] at hpc
    refine (panic_leafB (a := a) hp hA rfl hl.1 hr hi hpc fun _ ↦ ?_).mono fun _ hx ↦ .inr hx
    rcases hc with ⟨-, hc⟩ | ⟨⟨⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · obtain ⟨hB, b, wins, -, -, -, -, σ, ba, -, -, hx⟩ := id hV
      refine panicQ_dead hR.nine hR.small hR.le ?_ hR.n hR.rows h215 hx.len hl.2.1 hc
      rw [show (c1829.envAt cd g st.data).vars 93 = g 93 from rfl, hB.log]
      exact congrArg _ (Nat.pow_right_injective (Nat.le_refl 2) hR.steps)
    · rw [hs1] at hs
      cases hs
      exact absurd hi (by decide)
  · rcases hc with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨⟨hs1, g9⟩, n2⟩, n3⟩, n4⟩, hw⟩, g11⟩
    · unfold isStop at hc
      rw [hs] at hc
      rcases tgtE_cases ht with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] at hc <;> exact absurd hc (by decide)
    have hi : t.e.B.i = 1856 := by rw [hs] at hs1; exact Stop.at.inj hs1
    rw [hi] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨o1, o2⟩ := oldTo_spec ho (.inl hs) rfl
    obtain ⟨hm, -, hpc⟩ := hl
    rw [hs] at hpc
    have he : ∀ j < 209, gOf (σB { B := c1856 } lf.S) (c1829.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low o2 _ hj
    refine .done _ (.inl ⟨_, hA.edge hm hpc hok (fresh2_none o1) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦
        absurd hq List.not_mem_nil)
      (fun _ _ _ ↦ ⟨L, ?_, .inr ⟨?_, hpast, ?_⟩⟩), hK.trans (hV.kp h hS8 hA rfl hm hw (fun j hj ↦ he j (by omega)))⟩)
    · exact ⟨hR.log, hR.nine, hR.small, hR.le, hR.steps, (he 29 (by omega)).trans hR.n,
        ((he 205 (by omega)).trans hR.exec).trans (he 29 (by omega)).symm,
        (gOf_none (Option.isNone_iff_eq_none.1 n2)).trans hR.rows, (gOf_none (Option.isNone_iff_eq_none.1 n3)).trans
            hR.blks,
        (gOf_none (Option.isNone_iff_eq_none.1 n4)).trans hR.lg, hR.size⟩
    · refine ⟨?_, (gOf_some (beq_iff_eq.2 g11)).trans (he 207 (by omega)).symm⟩
      rw [he 207 (by omega), gOf_some (beq_iff_eq.2 g9)]
      show (if (!CmpOp.apply .eq .W64 (g 206) (BitVec.ofNat 64 18446744073709551615)) = true then g 207 else
          BitVec.ofNat 64 0) = g 207
      obtain ⟨-, b, wins, -, -, -, -, σ, ba, -, -, hx⟩ := hV
      have hne : g 206 ≠ BitVec.ofNat 64 18446744073709551615 := fun hz ↦ by
        have := hx.cap.2
        rw [hz] at this
        exact absurd this (by decide)
      have : CmpOp.apply .eq .W64 (g 206) (BitVec.ofNat 64 18446744073709551615) = false := by
        simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne]
        exact hne
      rw [this]
      rfl
    · refine hV.keep h hS8 hA rfl hm hw (fun j hj ↦ he j (by omega)) (he 204 (by omega)) fun σ ba b hl hx ↦ ?_
      have hbl' : blocksE (gOf (σB { B := c1856 } lf.S) (c1829.envAt cd g st.data)) ba b = blocksE g ba b := by
        unfold blocksE gbOf
        rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
      obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := hx
      refine ⟨by rw [he 207 (by omega), he 206 (by omega)]; exact x1, by rw [he 206 (by omega)]; exact x2, by
          rw [he 208 (by omega)]; exact x3,
        by rw [he 207 (by omega), he 206 (by omega)]; exact x4, by rw [he 207 (by omega), he 206 (by omega)]; exact x5,
        by rw [he 207 (by omega), he 206 (by omega), hbl']; exact x6, fun i hi ↦ ?_⟩
      rw [he 207 (by omega)]
      refine (x7 i hi).of_agree fun j hj ↦ hl _ (x5 _ ?_)
      rw [add_ofNat_add]
      exact inR _ (by have := x2.1; omega)
  · rcases hc with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · unfold isStop at hc
      rcases hs with hs | hs <;> rw [hs] at hc <;> cases hc
    · rw [hs1] at hs
      rcases hs with hs | hs <;> cases hs

/-- **From the windows' end** to D3's start. -/
theorem end_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hbl : BlockLanesS Stp rt Sr)
    (hA : AtT cd m0 c1790 (PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX) g st) {g0 : Nat → BitVec 64} {d0 : DataMem}
    (hK : Kp g0 d0 g st.data.dmem) :
    Eventually (step1 Host.exe) (At1856K Stp cold rt S σ0 T pool wp cell sc a cd tb m0 g0 d0) st := by
  have hS8 : 8 ≤ S := by omega
  refine AtT.walkB hp hA pad_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  unfold chkP at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨ho, hc⟩ := hc
  rcases hlf with ⟨i, hs, hi, -, hr⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l, hs, hret, ht, hcall, hok⟩
  · have hpc := hl.2.2
    rw [hs] at hpc
    refine (panic_leafB (a := a) hp hA rfl hl.1 hr hi hpc fun hf ↦ ?_).mono fun _ hx ↦ .inr hx
    rcases hc with ⟨-, hc⟩ | ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩⟩
    · obtain ⟨hB, -, -, -, -, -, -, σ, ba, hP, -, -⟩ := id hA.p
      obtain ⟨hn, hs⟩ := blocks_len h hB.base
      refine panicP_dead hs hn ?_ ?_ hl.2.1 hc
      · exact hB.log.trans (congrArg _ hf.height)
      · rw [hf.rows]
        exact keccak_len h hS8 hB.base.2.1 hP
    · rw [hs1] at hs
      cases hs
    · rw [hs1] at hs
      cases hs
      exact absurd hi (by decide)
  · rcases hc with ⟨hc, -⟩ | ⟨⟨c1, c2⟩, hc⟩
    · unfold isStop at hc
      rw [hs] at hc
      rcases tgtE_cases ht with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] at hc <;> exact absurd hc (by decide)
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨hs1, c3⟩, hnum⟩, g6⟩, hw⟩
    · rw [hs1] at hs; cases hs
    have hi : t.e.B.i = 1856 := by rw [hs] at hs1; exact Stop.at.inj hs1
    rw [hi] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨o1, o2⟩ := oldTo_spec ho (.inl hs) rfl
    have hV := hA.p
    obtain ⟨hB, b, wins, w1, -, -, -, σ, ba, hP, hb, -⟩ := id hV
    have h58 := steps_fit w1 hb hB.steps.2
    obtain ⟨hm, hcs, hpc⟩ := hl
    rw [hs] at hpc
    simp only [nums, Bool.and_eq_true, beq_iff_eq] at hnum
    obtain ⟨⟨⟨⟨n204, n205⟩, n212⟩, n213⟩, n214⟩ := hnum
    have he : ∀ j < 200, gOf (σB { B := c1856 } lf.S) (c1790.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low o2 _ hj
    obtain ⟨L, hR, hpast⟩ := rowsAt_of (g' := gOf (σB { B := c1856 } lf.S) (c1790.envAt cd g st.data)) h hB (E :=
        c1790.envAt cd g st.data) rfl h58 hcs
      c1 c2 (he 29 (by omega)) (gOf_some (beq_iff_eq.2 n205)) (keccak_len h hS8 hB.base.2.1 hP)
          h.args.1.2.2.2.2.2.1.2.2.2.2.2.1.2.1.1 (gOf_some (beq_iff_eq.2 n212))
          (gOf_some (beq_iff_eq.2 n213)) (gOf_some (beq_iff_eq.2 n214))
    refine .done _ (.inl ⟨_, hA.edge hm hpc hok (fresh2_none o1) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦
        absurd hq List.not_mem_nil)
      (fun _ _ _ ↦ ⟨L, hR, .inl ⟨gOf_some (beq_iff_eq.2 g6), fun hx ↦ absurd ((hpast true c3).2 hx) (by decide), ?_⟩⟩), hK.trans (hV.kp h hS8 hA rfl hm hw he)⟩)
    have h204 : gOf (σB { B := c1856 } lf.S) (c1790.envAt cd g st.data) 204 = g 204 :=
        gOf_none (Option.isNone_iff_eq_none.1 n204)
    exact hV.keep h hS8 hA rfl hm hw he h204 fun _ _ _ _ _ ↦ trivial
  · rcases hc with ⟨hc, -⟩ | ⟨⟨c1, c2⟩, hc⟩
    · unfold isStop at hc
      rcases hs with hs | hs <;> rw [hs] at hc <;> cases hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, c3⟩, hnum⟩, n215⟩, r1⟩, r2⟩, r3⟩, r4⟩, hsl⟩, hw⟩ | ⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩
    swap
    · rw [hs1] at hs; rcases hs with hs | hs <;> cases hs
    have hi : t.e.B.i = 1829 := hret
    rw [hi] at ht
    have ht' := ht
    obtain rfl := Option.some.inj ht'
    exact (lanes_step (Stp := Stp) h hSr hbl hA ht hs1 hok ho hw hnum n215 r1 r2 r3 r4 hsl c1 c2 c3 hl).bind fun st2
        hx ↦
      hx.elim (fun ⟨g', hA', hK'⟩ ↦ padr_step hp h hS8 hA' (hK.trans hK')) fun hx ↦ .done _ (.inr hx)

/-- **S3: from D2's end (1552) to D3's start (1856)**, or a stop: `build`'s windows, the rows' numbers, the padding
block's lanes. -/
theorem s3_run_kp (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hbl : BlockLanesS Stp rt Sr)
    (hA : AtT cd m0 c1552 (PSk cold rt S σ0 T pool wp cell sc a cd tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (At1856K Stp cold rt S σ0 T pool wp cell sc a cd tb m0 g st.data.dmem) st :=
  Eventually.bind (wins_run (Stp := Stp) hp h (by omega) hA) fun _ hx ↦ hx.elim (fun ⟨_, hA, hK⟩ ↦ end_step hp h hSr hbl hA hK)
      fun hx ↦
      .done _ (.inr hx)

/-- **S3: from D2's end (1552) to D3's start (1856)**, or a stop: `build`'s windows, the rows' numbers, the padding
block's lanes. -/
theorem s3_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hbl : BlockLanesS Stp rt Sr)
    (hA : AtT cd m0 c1552 (PSk cold rt S σ0 T pool wp cell sc a cd tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (At1856 Stp cold rt S σ0 T pool wp cell sc a cd tb m0) st :=
  (s3_run_kp hp h hSr hbl hA).mono fun _ hx ↦ hx.imp (fun ⟨g, hA, _⟩ ↦ ⟨g, hA⟩) id

end

end

#guard_axioms ProverAsm.Layout.X64.Build.S3.s3_run

end ProverAsm.Layout.X64.Build.S3
