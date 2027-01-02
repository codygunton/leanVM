module

public import ProverAsm.Layout.X64.Build.FencesTail
public import ProverAsm.Layout.X64.Build.S3.Wins
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.S3.Cuts
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.D1Pub
public import ProverAsm.Layout.X64.Build.S3.Loop
public import ProverAsm.Layout.X64.Build.D1Pub

/-!
# S3's windows, run (x86-64): from D2's end (1552) to 1790

- `first_step`: the `KECCAK` words' windows redirected, `q_keccak`'s taken; to the spare slots' loop, its end, or a
stop.
- `slot_step`: spare slot `k` handed out. `wins_run`: all of them, to `build`'s windows.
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
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64}
    {sc
    : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {Stp : MachineState → Prop} [PanicOk Stp a]

omit [Host] in
theorem ofNat_inj {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **An output or input word's buffer** (ghosts from 101 and 137), as its `Vec` says it. -/
theorem vec_ghost (hA : AtT cd m0 c1552 (PSk cold rt S σ0 T pool wp cell sc a cd tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st)
    {r j i : Nat} {p : BitVec 64} {n : Nat}
    (hw : (⟨r, 24 * i + 8, 8, .var j⟩ : Write) ∈ c1552.words) (hv : VecAt st.data.dmem
    (off ((c1552.envAt cd g st.data).base r) (24 * i)) p n) : g j = p := by
  obtain ⟨cap, -, h2, -⟩ := hv
  have h1 := D1.word_at hA hw rfl rfl
  have h2 := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h2
  rw [off, off, add_ofNat_add] at h2
  exact BitVec.eq_of_toNat_eq (h1.2.symm.trans h2.2)

omit [Host] [PanicOk Stp a] in
/-- `q_keccak`'s window has `64` slots a row. -/
theorem win5_len (hf : StopFacts a) {n : Nat} {b : Bufs} {wins : Array Win}
    (hsp : splitStack (bufs0 n (stepsOf a)) a.stackLayout.placements = some (b, wins)) :
    (wins.getD 5 Win.empty).len = 64 * stepsOf a := by
  obtain ⟨p, hp, hv⟩ := hf.window
  refine (split_len hsp hp).trans ?_
  rw [hv, Nat.pow_add, Nat.mul_comm]
  rfl

/-- **From D2's end**: the words' windows redirected, `q_keccak`'s taken. -/
theorem first_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c1552 (PSk cold rt S σ0 T pool wp cell sc a cd tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (AfterW Stp cold rt S σ0 T pool wp cell sc a cd tb m0 g st.data.dmem 0) st := by
  obtain ⟨⟨hB0, b, wins, hsp, σ, ba, P0, hb⟩, h91⟩ := hA.p
  have hB : BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data := ⟨hB0, h91⟩
  have hP := P0.toL h
  have hsz := hb.wins.1
  obtain ⟨h96, h61⟩ := hB.steps
  have h93 := hB.log
  have hst : stepsOf a = 2 ^ a.stackLayout.taus.getD opKeccak 0 := rfl
  have h58 := steps_fit hsp hb h61
  have hl58 : a.stackLayout.taus.getD opKeccak 0 ≤ 58 := by
    rw [hst] at h58
    exact (Nat.pow_le_pow_iff_right (by decide)).1 h58
  have hs0 : 0 < stepsOf a := Nat.two_pow_pos _
  have hqs : qkeccakSlots = 50 := qkeccakSlots_eq
  obtain ⟨v1, v2, v3⟩ := WinsAt.get hb.wins (c := 5) (by decide)
  obtain ⟨u1, -⟩ := split_win hsp 5
  have hbase : (c1552.envAt cd g st.data).base rWin = g 173 := rfl
  have e88 : (Sym.load rWin 88 8).eval (c1552.envAt cd g st.data) = BitVec.ofNat 64 (wins.getD 5 Win.empty).len :=
    ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by rw [hbase]; exact v1)
  have h50 : (Sym.bin .shl .W64 (.lit 50) (.var 93)).eval (c1552.envAt cd g st.data) = BitVec.ofNat 64
      (50 * stepsOf a) := fifty_eval h93 hl58
  refine AtT.walkB hp hA first_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  unfold chkA at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨ho, hc⟩ := hc
  rcases hlf with ⟨i, hs, hi, -, hr⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l, hs, -⟩
  · have hpc := hl.2.2
    rw [hs] at hpc
    refine (panic_leafB (a := a) hp hA rfl hl.1 hr hi hpc fun hf ↦ ?_).mono fun _ hx ↦ .inr (.inr hx)
    rcases hc with ⟨-, hcl⟩ | ⟨-, ⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩ | ⟨⟨hs1, -⟩, -⟩⟩
    · -- the window holds the states
      have hx : CmpOp.apply .ult .W64 ((Sym.load rWin 88 8).eval (c1552.envAt cd g st.data))
          ((Sym.bin .shl .W64 (.lit 50) (.var 93)).eval (c1552.envAt cd g st.data)) = true :=
        mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcl)
      have v2' := v2
      rw [win5_len hf hsp] at v2'
      rw [e88, h50, win5_len hf hsp] at hx
      simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits] at hx
      rw [Nat.mod_eq_of_lt v2', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) v2')] at hx
      omega
    all_goals
      rw [hs1] at hs
      cases hs
      exact absurd hi (by decide)
  · have hns : isStop lf = false := by
      unfold isStop
      rw [hs]
      have : t.e.B.i = 1781 ∨ t.e.B.i = 1790 := by
        unfold tgtW at ht
        split at ht
        · rename_i he; exact .inl he
        · rename_i he; exact .inr he
        · cases ht
      rcases this with e | e <;> rw [e] <;> decide
    rw [hns] at hc
    obtain ⟨⟨hf, hcl⟩, hc⟩ := hc.resolve_left fun hx ↦ Bool.noConfusion hx.1
    -- the window holds the states
    have hle : qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len := by
      have := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcl)
      have : CmpOp.apply .ult .W64 ((Sym.load rWin 88 8).eval (c1552.envAt cd g st.data))
          ((Sym.bin .shl .W64 (.lit 50) (.var 93)).eval (c1552.envAt cd g st.data)) = false := this
      rw [e88, h50] at this
      simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits] at this
      rw [hqs]
      omega
    have hl0 : (wins.getD 5 Win.empty).len ≠ 0 := by
      have : 0 < qkeccakSlots * stepsOf a := Nat.mul_pos (by rw [hqs]; decide) hs0
      omega
    have e80 : (Sym.load rWin 80 8).eval (c1552.envAt cd g st.data) = g 95 + BitVec.ofNat 64
        (8 * (wins.getD 5 Win.empty).off) := by
      have : (Sym.load rWin 80 8).eval (c1552.envAt cd g st.data) = _ := ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
          rw [hbase]; exact v3 hl0)
      rw [this, u1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show ba.q + _ = _
      rw [hb.q]
    have hr0 : (rest0.eval (c1552.envAt cd g st.data)).toNat = nSp (stepsOf a) (wins.getD 5 Win.empty) * stepsOf a := by
      have := rest0_eval (E := c1552.envAt cd g st.data) h93 h96 hl58 v2 e88 (by rw [hqs] at hle; exact hle)
      unfold nSp
      rw [hqs]
      exact this
    have key : ∀ c < nCols, match first3 c with
        | some (p, n) => (n.eval (c1552.envAt cd g st.data)).toNat =
            ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) 0).getD c Win.empty).len ∧
            (((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) 0).getD c Win.empty).len ≠ 0 →
                p.eval (c1552.envAt cd g st.data) =
              ba.at ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) 0).getD c Win.empty).buf +
                BitVec.ofNat 64 (8 * ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) 0).getD c
                    Win.empty).off))
        | none => (winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) 0).getD c Win.empty = wins.getD c
            Win.empty := fun c hcn ↦ by
      have hW : winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) 0 = winsV (stepsOf a) wins := by
        unfold winsK
        rw [Nat.fold_zero]
      have h96n : (g 96).toNat = stepsOf a := ofNat_inj h96 (by omega)
      rw [hW, winsV_getD _ _ hsz]
      unfold first3
      by_cases c5 : c = 5
      · subst c5
        exact ⟨rfl, fun h ↦ absurd rfl h⟩
      · simp only [c5, ↓reduceIte]
        by_cases c1 : 116 ≤ c ∧ c < 152
        · simp only [c1, and_self, ↓reduceIte]
          refine ⟨h96n, fun _ ↦ ?_⟩
          show g (101 + (c - 116)) = ba.words (c - 116) + BitVec.ofNat 64 (8 * 0)
          rw [BitVec.add_zero]
          exact vec_ghost hA ((by decide +kernel : ∀ w < 36, (⟨20, 24 * w + 8, 8, .var (101 + w)⟩ : Write) ∈
              c1552.words) _ (by omega))
            (hb.words (c - 116) (Nat.lt_of_lt_of_eq (by omega : c - 116 < 36) (by decide))).1
        · simp only [c1, ↓reduceIte]
          by_cases c2 : 152 ≤ c ∧ c < 179
          · simp only [c2, and_self, ↓reduceIte]
            refine ⟨h96n, fun _ ↦ ?_⟩
            show g (137 + (c - 152)) = ba.inputs (c - 152) + BitVec.ofNat 64 (8 * 0)
            rw [BitVec.add_zero]
            exact vec_ghost hA ((by decide +kernel : ∀ w < 27, (⟨21, 24 * w + 8, 8, .var (137 + w)⟩ : Write) ∈
                c1552.words) _ (by omega))
              (hb.inputs (c - 152) (Nat.lt_of_lt_of_eq (by omega : c - 152 < 27) (by decide))).1
          · simp only [c2, ↓reduceIte]
    have hcond := @leCond_eval _ (c1552.envAt cd g st.data) lf rest0
    rcases hc with ⟨⟨⟨⟨hs1, hle0⟩, g2⟩, g3⟩, g4⟩ | ⟨⟨hs1, hle0⟩, g4⟩
    · have hi : t.e.B.i = 1781 := by rw [hs] at hs1; exact Stop.at.inj hs1
      have ht' := ht
      rw [hi] at ht'
      obtain rfl := Option.some.inj ht'
      have hv := (hcond hl.2.1 hle0).2 rfl
      rw [hr0, show ((c1552.envAt cd g st.data).vars 96).toNat = stepsOf a from ofNat_inj h96 (by omega)] at hv
      have hpos : 0 < nSp (stepsOf a) (wins.getD 5 Win.empty) := Nat.pos_of_ne_zero fun hz ↦
          by rw [hz, Nat.zero_mul] at hv; omega
      refine .done _ (.inl ⟨by decide, _, wins_to h hS8 hA rfl hB hsp hsz hle hP hb hl ht hs hok ho hf key
          (Nat.zero_le _) ((gOf_some g4).trans e80)
        ⟨hpos, ?_, ?_⟩⟩)
      · rw [gOf_some g2, hr0, Nat.sub_zero]
      · rw [gOf_some g3, gOf_some g4, hqs, Nat.zero_mul, Nat.add_zero]
        show (Sym.load rWin 80 8).eval (c1552.envAt cd g st.data) + BinOp.apply .mul .W64
            ((Sym.bin .shl .W64 (.lit 50) (.var 93)).eval (c1552.envAt cd g st.data))
          (BitVec.ofNat 64 8) = _
        rw [h50]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul]
        rw [Nat.mul_comm 8]
    · have hi : t.e.B.i = 1790 := by rw [hs] at hs1; exact Stop.at.inj hs1
      have ht' := ht
      rw [hi] at ht'
      obtain rfl := Option.some.inj ht'
      have hv := (not_congr (hcond hl.2.1 hle0)).2 (by decide)
      rw [hr0, show ((c1552.envAt cd g st.data).vars 96).toNat = stepsOf a from ofNat_inj h96 (by omega)] at hv
      have hz : nSp (stepsOf a) (wins.getD 5 Win.empty) = 0 := by
        rcases Nat.eq_zero_or_pos (nSp (stepsOf a) (wins.getD 5 Win.empty)) with hx | hx
        · exact hx
        · exact absurd (Nat.le_mul_of_pos_left _ hx) hv
      exact .done _ (.inr (.inl ⟨_, wins_to h hS8 hA rfl hB hsp hsz hle hP hb hl ht hs hok ho hf key (Nat.zero_le _)
          ((gOf_some (beq_iff_eq.2 g4)).trans e80) hz.symm⟩))
  · rcases hc with ⟨hc, -⟩ | ⟨-, ⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩ | ⟨⟨hs1, -⟩, -⟩⟩
    · unfold isStop at hc
      rcases hs with hs | hs <;> rw [hs] at hc <;> cases hc
    all_goals rw [hs1] at hs; rcases hs with hs | hs <;> cases hs

/-- **Spare slot `k`.** -/
theorem slot_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hk : k < 49)
    (hA : AtT cd m0 (c1781 k) (PW cold rt S σ0 T pool wp cell sc a cd tb m0 (XL a k) k) g st) {g0 : Nat → BitVec 64} {d0 : DataMem}
    (hK : Kp g0 d0 g st.data.dmem) :
    Eventually (step1 Host.exe) (AfterW Stp cold rt S σ0 T pool wp cell sc a cd tb m0 g0 d0 (k + 1)) st := by
  obtain ⟨hB, b, wins, hsp, hsz, hle, -, h204, ⟨hkn, h202, h203⟩, σ, ba, hP, hb⟩ := hA.p
  obtain ⟨h96, h61⟩ := hB.steps
  have hs0 : 0 < stepsOf a := Nat.two_pow_pos _
  obtain ⟨u1, -⟩ := split_win hsp 5
  have h96n : (g 96).toNat = stepsOf a := ofNat_inj h96 (by omega)
  have hr1 : (rest1.eval ((c1781 k).envAt cd g st.data)).toNat = (nSp (stepsOf a) (wins.getD 5 Win.empty) - (k + 1)) *
      stepsOf a := by
    show (BinOp.apply .sub .W64 (g 202) (g 96)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    have e : (nSp (stepsOf a) (wins.getD 5 Win.empty) - k) * stepsOf a = (nSp (stepsOf a) (wins.getD 5 Win.empty) -
        (k + 1)) * stepsOf a + stepsOf a := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have := (g 202).isLt
    rw [BitVec.toNat_sub, h202, h96n, e]
    rw [h202, e] at this
    omega
  have hcw : col3 k < nCols := by unfold col3 nCols; split <;> omega
  have hw := List.all_eq_true.1 loop_ok k (List.mem_range.2 hk)
  refine AtT.walkB hp hA hw hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  unfold chkL at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨ho, hc⟩ := hc
  rcases hlf with ⟨i, hs, hi, -, hr⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l, hs, -⟩
  · have hpc := hl.2.2
    rw [hs] at hpc
    refine (panic_leafB (a := a) hp hA rfl hl.1 hr hi hpc fun hf ↦ ?_).mono fun _ hx ↦ .inr (.inr hx)
    rcases hc with ⟨⟨-, hle0⟩, hk14⟩ | ⟨-, ⟨⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩, -⟩ | ⟨⟨hs1, -⟩, -⟩⟩
    · -- there are `14` spare slots
      have hv := (@leCond_eval _ ((c1781 k).envAt cd g st.data) lf rest1 _ hl.2.1 hle0).2 rfl
      have hz : nSp (stepsOf a) (wins.getD 5 Win.empty) - (k + 1) = 0 := by
        unfold nSp
        rw [win5_len hf hsp, qkeccakSlots_eq, ← Nat.sub_mul, Nat.mul_div_cancel _ hs0]
        omega
      rw [hr1, hz, show (((c1781 k).envAt cd g st.data).vars 96).toNat = stepsOf a from h96n] at hv
      omega
    all_goals
      rw [hs1] at hs
      cases hs
      exact absurd hi (by decide)
  · have hns : isStop lf = false := by
      unfold isStop
      rw [hs]
      have : t.e.B.i = 1781 ∨ t.e.B.i = 1790 := by
        unfold tgtW at ht
        split at ht
        · rename_i he; exact .inl he
        · rename_i he; exact .inr he
        · cases ht
      rcases this with e | e <;> rw [e] <;> decide
    rw [hns] at hc
    obtain ⟨hf, hc⟩ := hc.resolve_left fun hx ↦ Bool.noConfusion hx.1.1
    have key : ∀ c < nCols, match slot3 k c with
        | some (p, n) => (n.eval ((c1781 k).envAt cd g st.data)).toNat =
            ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) (k + 1)).getD c Win.empty).len ∧
            (((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) (k + 1)).getD c Win.empty).len ≠ 0 →
                p.eval ((c1781 k).envAt cd g st.data) =
              ba.at ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) (k + 1)).getD c Win.empty).buf
                  +
                BitVec.ofNat 64 (8 * ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) (k + 1)).getD
                    c Win.empty).off))
        | none => (winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) (k + 1)).getD c Win.empty =
            (winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k).getD c Win.empty := fun c hcn ↦ by
      rw [winsK_succ, getD_set (by rw [winsK_size, winsV_size, hsz]; exact hcw)]
      unfold slot3
      by_cases hc : c = col3 k
      · simp only [hc, ↓reduceIte]
        refine ⟨h96n, fun _ ↦ ?_⟩
        show g 203 = ba.at (wins.getD 5 Win.empty).buf + _
        rw [u1, h203, h204, show ba.at .stack = g 95 from hb.q, add_ofNat_add]
        congr 2
        omega
      · simp only [hc, ↓reduceIte]
    have hcond := @leCond_eval _ ((c1781 k).envAt cd g st.data) lf rest1
    have h204' : ∀ {B : EdgeB}, ((σB B lf.S).lookup 204).isNone = true → gOf (σB B lf.S) ((c1781 k).envAt cd g st.data)
        204 =
        g 95 + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off) := fun hn ↦
            (gOf_none (Option.isNone_iff_eq_none.1 hn)).trans h204
    rcases hc with ⟨⟨⟨⟨⟨hs1, hk1⟩, hle0⟩, g2⟩, g3⟩, g4⟩ | ⟨⟨hs1, hle0⟩, g4⟩
    · have hi : t.e.B.i = 1781 := by rw [hs] at hs1; exact Stop.at.inj hs1
      have ht' := ht
      rw [hi] at ht'
      obtain rfl := Option.some.inj ht'
      have hv := (hcond hl.2.1 hle0).2 rfl
      rw [hr1, show (((c1781 k).envAt cd g st.data).vars 96).toNat = stepsOf a from h96n] at hv
      have hpos : k + 1 < nSp (stepsOf a) (wins.getD 5 Win.empty) := by
        rcases Nat.lt_or_ge (k + 1) (nSp (stepsOf a) (wins.getD 5 Win.empty)) with hx | hx
        · exact hx
        · rw [Nat.sub_eq_zero_of_le hx, Nat.zero_mul] at hv; omega
      refine .done _ (.inl ⟨hk1, _, Kp.lift (wins_to h hS8 hA rfl hB hsp hsz hle hP hb hl ht hs hok ho hf key (Nat.le_of_lt hpos)
          (h204' g4) ⟨hpos, ?_, ?_⟩) hK⟩)
      · rw [gOf_some g2, hr1]
      · rw [gOf_some g3, h204' g4]
        show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 96) (BitVec.ofNat 64 8)) (g 203) = _
        rw [h203, h96, h204]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul]
        rw [BitVec.add_comm, add_ofNat_add]
        congr 2
        rw [Nat.add_mul k 1, Nat.one_mul]
        omega
    · have hi : t.e.B.i = 1790 := by rw [hs] at hs1; exact Stop.at.inj hs1
      have ht' := ht
      rw [hi] at ht'
      obtain rfl := Option.some.inj ht'
      have hv := (not_congr (hcond hl.2.1 hle0)).2 (by decide)
      rw [hr1, show (((c1781 k).envAt cd g st.data).vars 96).toNat = stepsOf a from h96n] at hv
      have hz : k + 1 = nSp (stepsOf a) (wins.getD 5 Win.empty) := by
        rcases Nat.lt_or_ge (k + 1) (nSp (stepsOf a) (wins.getD 5 Win.empty)) with hx | hx
        · exact absurd (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hx)) hv
        · omega
      exact .done _ (.inr (.inl ⟨_, Kp.lift (wins_to h hS8 hA rfl hB hsp hsz hle hP hb hl ht hs hok ho hf key (Nat.le_of_eq hz)
          (h204' g4) hz) hK⟩))
  · rcases hc with ⟨⟨hc, -⟩, -⟩ | ⟨-, ⟨⟨⟨⟨⟨hs1, -⟩, -⟩, -⟩, -⟩, -⟩ | ⟨⟨hs1, -⟩, -⟩⟩
    · unfold isStop at hc
      rcases hs with hs | hs <;> rw [hs] at hc <;> cases hc
    all_goals rw [hs1] at hs; rcases hs with hs | hs <;> cases hs

/-- **The facts with `build`'s windows**: `wins` are `split_stack`'s, `q_keccak`'s window (at ghost 204) holds the
states; `X` says more. -/
@[expose] def PV (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (X : RtState → BufAddrs → Bufs → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ ∃ b wins,
    splitStack (bufs0 (g 94).toNat (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧ wins.size = nCols ∧
    qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len ∧ g 204 = g 95 + BitVec.ofNat 64
        (8 * (wins.getD 5 Win.empty).off) ∧
    ∃ σ ba, PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ d ∧
      BufMem σ0 m0 a g ba b (spareWindows (winsV (stepsOf a) wins) (wins.getD 5 Win.empty) (stepsOf a)) σ d ∧ X σ ba b d

/-- No more said. -/
abbrev noX : RtState → BufAddrs → Bufs → MachineData → Prop := fun _ _ _ _ ↦ True

theorem loop_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) :
    ∀ {g0 : Nat → BitVec 64} {d0 : DataMem} n k st, 49 - k < n → AfterW Stp cold rt S σ0 T pool wp cell sc a cd tb m0 g0 d0 k st → Eventually (step1 Host.exe)
        (fun st ↦
      (∃ g, AtT cd m0 c1790 (PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX) g st ∧ Kp g0 d0 g st.data.dmem) ∨ Stp st) st := by
  intro g0 d0 n
  induction n with
  | zero => intro k st hn; omega
  | succ n ih =>
    intro k st hn hx
    rcases hx with ⟨hk, g, hA, hK⟩ | ⟨g, hA, hK⟩ | hx
    · exact Eventually.bind (slot_step (Stp := Stp) hp h hS8 hk hA hK) fun st1 h1 ↦ ih (k + 1) st1 (by omega) h1
    · refine .done _ (.inl ⟨g, hA.imp ?_, hK⟩)
      obtain ⟨hB, b, wins, h1, h2, h3, -, h5, rfl, σ, ba, h7, h8⟩ := hA.p
      exact ⟨hB, b, wins, h1, h2, h3, h5, σ, ba, h7, h8, trivial⟩
    · exact .done _ (.inr hx)

/-- **S3's windows, run**: from D2's end to 1790, or a stop. -/
theorem wins_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c1552 (PSk cold rt S σ0 T pool wp cell sc a cd tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtT cd m0 c1790
        (PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX) g' st' ∧ Kp g st.data.dmem g' st'.data.dmem) ∨
        Stp st') st :=
  Eventually.bind (first_step (Stp := Stp) hp h hS8 hA) fun st1 h1 ↦ loop_run hp h hS8 _ 0 st1 (Nat.lt_succ_self _) h1

end

end

#guard_axioms ProverAsm.Layout.X64.Build.S3.wins_run

end ProverAsm.Layout.X64.Build.S3
