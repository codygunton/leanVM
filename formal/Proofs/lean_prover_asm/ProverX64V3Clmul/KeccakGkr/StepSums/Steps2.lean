module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Steps1
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `step_sums`' sums trampoline: a task's chunk

`callStk`: the frame as a callee of the trampoline finds it. `s41`: the chunk's first element and its blocks, then `memset` of `out`. `s69`: the
first group, or the next task if there is none.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR)

public section

/-! ## Values -/

theorem and_self_eq (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by simp [BinOp.apply, low_W64, ext_W64]

/-- `a + 24 G`, as the code computes a group's entry. -/
theorem entry_val (a : BitVec 64) (G : Nat) : BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 G)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 G) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = a + BitVec.ofNat 64 (24 * G) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  exact congrArg (fun n ↦ a + BitVec.ofNat 64 n) (by omega)

theorem shl_val (a : Nat) {s : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (a * 2 ^ s) := by
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod])

theorem tri_val (a : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (3 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

theorem mul_val (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul]

variable [Kraken.Labels] {L : Lay} {x : Ctx}

theorem Ok.t_lt (h : Ok L x) {t : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : AtT x t g d) :
    t < x.y.tasks ∧ 512 * t + 512 ≤ x.y.n ∧ x.y.n < 2 ^ 64 ∧ t < 2 ^ 64 := by
  have h1 := hP.t2; have h2 := h.le; have h3 := h.nums
  omega

/-- The chunk's first element, as the code computes it. -/
theorem chunk_val (h : Ok L x) {t : Nat} : BinOp.apply .add .W64 x.y.buf (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64
      (BitVec.ofNat 64 512) (BitVec.ofNat 64 t)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 512) (BitVec.ofNat 64 t))
        (BitVec.ofNat 64 2))) (BitVec.ofNat 64 (L.K + 2))) = x.y.elA (x.y.lo t) := by
  have hK := h.K
  rw [mul_val, tri_val, shl_val _ (by rcases h.hL with rfl | rfl <;> decide), Layout.elA, Layout.lo, hK]
  show x.y.buf + _ = _
  refine congrArg (fun n ↦ x.y.buf + BitVec.ofNat 64 n) ?_
  rcases h.hL with rfl | rfl
  · show 3 * (512 * t) * 2 ^ 3 = 24 * (512 * 1 * t); omega
  · show 3 * (512 * t) * 2 ^ 4 = 24 * (512 * 2 * t); omega

/-- The chunk's end, as the code computes it. -/
theorem end_val (h : Ok L x) {t : Nat} : BinOp.apply .add .W64 (x.y.elA (x.y.lo t)) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 (L.K + 8))) = x.y.elA (x.y.hi t) := by
  have hK := h.K
  rw [tri_val, shl_val _ (by rcases h.hL with rfl | rfl <;> decide), Layout.hi, elA_add, hK]
  show x.y.elA (x.y.lo t) + _ = _
  refine congrArg (fun n ↦ x.y.elA (x.y.lo t) + BitVec.ofNat 64 n) ?_
  rcases h.hL with rfl | rfl <;> decide

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **The frame as a callee finds it**: RSP the frame's base, `Sf` bytes of stack below it, the frame mapped and the claim's. -/
theorem callStk (h : Ok L x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH A P g st) {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hsp : S.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = g 17 ∧ StackOk st1.data x.Sf ∧ Mapped st1.data.dmem (g 17) (fsz L + 8) ∧ (g 17).toNat + fsz L + 8 ≤ 2 ^ 64 ∧
      (∀ q, (g 17).toNat - x.Sf ≤ q.toNat → q.toNat < (g 17).toNat + fsz L → scratchRet x.m0 x.S q) := by
  have hf := hA.fixed; have hfb := h.fb hf; have hroom := h.room; have hrsp := h.rsp
  have hreg0 : (A.regions g)[0]? = some (g 17, fsz L + 8) := by rw [Cut.regions_get, hrs]; rfl
  have hr1 : rspOf st1.data = g 17 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := A.envAt k g st.data) hreg0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hin : ∀ q : BitVec 64, (g 17).toNat - x.Sf ≤ q.toNat → q.toNat < (g 17).toNat + fsz L + 8 → scratchRet x.m0 x.S q := fun q h1 h2 ↦
    (h.scrR q).2 (by omega)
  have hmap : ∀ q : BitVec 64, scratchRet x.m0 x.S q → (st1.data.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := q)
      (by rw [KeccakGkr.toNat_sub_of_le hrsp.1]; exact ((h.scrR q).1 hq).1)
      (by rw [KeccakGkr.toNat_sub_of_le hrsp.1]; have := ((h.scrR q).1 hq).2; omega)
    exact hm.kept_ro hA.wf _ (hA.kept _ (h.stk.2.2 i hi))
  refine ⟨hr1, ⟨by rw [hr1]; omega, by rw [hr1]; omega, fun i hi ↦ hmap _ ?_⟩, fun i hi ↦ hmap _ (h.frameB hf hi).1, by omega,
    fun q h1 h2 ↦ hin q h1 (by omega)⟩
  rw [hr1]
  have e : (g 17 - BitVec.ofNat 64 x.Sf).toNat = (g 17).toNat - x.Sf := KeccakGkr.toNat_sub_of_le (by omega)
  have e2 := toNat_off (a := g 17 - BitVec.ofNat 64 x.Sf) (n := x.Sf + 8) (by unfold NoWrap; omega) hi
  exact hin _ (by omega) (by omega)

omit [Host] in
/-- What `memset` leaves, as `CallOut`. -/
theorem memset_out {Sf : Nat} {o : BitVec 64} {m1 m2 : MachineData} (hd : reg m1 .rdi = o) (hn : (reg m1 .rdx).toNat = 1536)
    (h : UpToScratch Sf MemsetPost m1 m2 ∧ m2.df = false) : CallOut Sf o m1 m2 := by
  obtain ⟨⟨⟨d, ⟨-, -, hso, hsaved⟩, hsc⟩, hkept⟩, hdf⟩ := h
  rw [hd, hn] at hso
  exact ⟨fun q hq ↦ (hsc q fun hs ↦ hq (.inr hs)).trans (hso q fun ho ↦ hq (.inl ho)), ⟨hsaved.1, hkept⟩, hdf⟩

variable {code : List Directive} (C : TrampCode L code)

include C

/-- **The chunk**: its first element and its `8` blocks, then `memset` of `out`. -/
theorem s41 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) (hms : MemsetR tr x.Rd x.Wr x.Sf) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c41 L) (P41 x t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c69 L) (P69 x t) g' st') st := by
  obtain ⟨⟨hT, hbuf⟩, g60, g61⟩ := hA.p
  have hB := hT.toBase
  obtain ⟨ht, ht5, hn64, ht64⟩ := h.t_lt hT
  have htT : x.y.tasks < 2 ^ 64 := by have := h.nums; omega
  have hpast : ∀ {b : Bool}, (SBool.not (.cmp .ult .W64 (.var 50) (.bin .sub .W64 (.bin .sub .W64 (.var 60) (.lit 18446744073709551615))
      (.ite (.cmp .ult .W64 (.var 61) (.lit 1)) (.lit 1) (.lit 0))))).eval ((c41 L).envAt k g st.data) = b → b = false := by
    intro b hb
    rw [← hb]
    show (!SBool.eval _ _) = false
    rw [ev_ult]
    have e : Sym.eval ((c41 L).envAt k g st.data) (.bin .sub .W64 (.bin .sub .W64 (.var 60) (.lit 18446744073709551615))
        (.ite (.cmp .ult .W64 (.var 61) (.lit 1)) (.lit 1) (.lit 0))) = g 60 := by
      have h1 : SBool.eval ((c41 L).envAt k g st.data) (.cmp .ult .W64 (.var 61) (.lit 1)) = true := by
        rw [ev_ult]
        show decide ((g 61).toNat < _) = true
        rw [g61]; rfl
      simp only [Sym.eval, h1, BinOp.apply, low_W64, ext_W64]
      show g 60 - 18446744073709551615#64 - 1#64 = g 60
      bv_omega
    rw [e]
    show (!decide ((g 50).toNat < _)) = false
    rw [hT.g50, g60, toNat_ofNat_of ht64, toNat_ofNat_of htT, decide_eq_true ht]
    rfl
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.w41 ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩
    exact absurd (hpast hc.1) (by decide)
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hr1, hst1, hmp, htop, hin⟩ := callStk h hA (ex := []) (List.append_nil _).symm hm C.ok_w41.2.2
  have hreg0 : ((c41 L).envAt k g st.data).base 0 = g 17 := rfl
  have e128 := (h.frameB hA.fixed (i := 128 + L.d) (by unfold fsz; omega)).2
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 (128 + L.d) := by
    show st1.data.regs.get64 .rdi = _
    rw [args_reg C.a41 hm (r := .rdi) (v := .ptr 0 (128 + L.d : Nat)) (by simp)]
    show ((c41 L).envAt k g st.data).base 0 + BitVec.ofInt 64 ((128 + L.d : Nat) : Int) = _
    rw [hreg0, BitVec.ofInt_natCast]
  have hrdx : (reg st1.data .rdx).toNat = 1536 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [args_reg C.a41 hm (r := .rdx) (v := .lit 1536) (by simp)]; rfl
  have hoR : ∀ q, InRange (g 17 + BitVec.ofNat 64 (128 + L.d)) 1536 q → scratchRet x.m0 x.S q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e128]; unfold fsz at htop; omega), e128] at hq
    exact hin q (by omega) (by unfold fsz; omega)
  have hPc : (MemsetPre st1.data ∧ StackOk st1.data x.Sf ∧ CallRule st1.data) ∧ (∀ q, scratchRet st1.data x.Sf q → x.Rd q ∧ x.Wr q) ∧
      ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → x.Wr q := by
    refine ⟨⟨⟨⟨Nat.zero_le _, hst1.2.1, fun i hi ↦ ?_⟩, ?_, ?_, ?_⟩, hst1, h.rule hA.fixed hr1 (hm.df.trans hB.df)⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hr1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hmp i (by omega)
    · rw [hrdi, hrdx]
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hmp _ (by unfold fsz; omega)
    · rw [hrdi, hrdx]
      unfold NoWrap; rw [e128]; unfold fsz at htop; omega
    · rw [hrdi, hrdx, hr1]
      unfold Apart; rw [e128]; omega
    · rw [KeccakGkr.scratchRet_iff hst1.1 hst1.2.1, hr1] at hq
      have := hin q hq.1 (by unfold fsz; omega)
      exact ⟨.inr (.inr this), .inr this⟩
    · rw [hrdi, hrdx] at hq
      exact .inr (hoR q hq)
  have hb51 : gOf (σChunk L) ((c41 L).envAt k g st.data) 51 = BitVec.ofNat 64 8 := by
    show blocksS.eval ((c41 L).envAt k g st.data) = _
    have hsub : (Sym.bin .sub .W64 (.var 32) (wtS)).eval ((c41 L).envAt k g st.data) = BitVec.ofNat 64 (x.y.n - 512 * t) := by
      show BinOp.apply .sub .W64 (g 32) (BinOp.apply .mul .W64 (g 31) (g 50)) = _
      rw [hB.g31, hB.g32, hT.g50, mul_val]
      simp only [BinOp.apply, low_W64, ext_W64]
      have e : BitVec.ofNat 64 x.y.n = BitVec.ofNat 64 (x.y.n - 512 * t) + BitVec.ofNat 64 (512 * t) := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
      rw [e, BitVec.add_sub_cancel]
    have hc : (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.var 32) (wtS)) (.var 31))).eval ((c41 L).envAt k g st.data) = true := by
      show (!SBool.eval _ _) = true
      rw [ev_ult, hsub, toNat_ofNat_of (by omega)]
      show (!decide (_ < (g 31).toNat)) = true
      rw [hB.g31, decide_eq_false (by show ¬ _ < 512; omega)]
      rfl
    unfold blocksS
    simp only [Sym.eval] at hc ⊢
    rw [hc]
    show BinOp.apply .shr .W64 (g 31) _ = _
    rw [hB.g31]
    decide
  have hb52 : gOf (σChunk L) ((c41 L).envAt k g st.data) 52 = x.y.elA (x.y.lo t) := by
    show BinOp.apply .add .W64 (g 30) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 31) (g 50))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 31) (g 50)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 (L.K + 2))) = _
    rw [hB.g30, hB.g31, hT.g50, chunk_val h]
  exact callE (B := c69 L) h hA hB (ex := []) (List.append_nil _).symm (fun r j n _ hn ↦ by simp at hn) hm hpc hms hPc
    (fun m2 hq ↦ memset_out hrdi hrdx hq) rfl C.ok_w41 rfl rfl rfl (fun j h1 h2 ↦ by interval_cases j <;> rfl) fun st2 _ hB2 hb2 ↦
      ⟨{ hB2 with t1 := hT.t1, t2 := hT.t2, g50 := hT.g50, g51 := hb51, g52 := hb52 }, buffer_congr hb2 hbuf⟩

/-- **The first group**, or the next task if there is none. -/
theorem s69 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c69 L) (P69 x t) g st) :
    Eventually tr (fun st' ↦ (∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c15 L) (P15 x t) g' st') ∨
      (0 < x.y.gs.length ∧ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c98 L) (P98 x t 0) g' st')) st := by
  obtain ⟨hI, hbuf⟩ := hA.p
  have hB := hI.toBase
  have hL64 := h.nums.2.2.2.2
  have egs : groupsS.eval ((c69 L).envAt k g st.data) = BitVec.ofNat 64 x.y.gs.length := by
    show (if SBool.eval _ _ = true then g 38 else g 36) = _
    rw [hB.g38, hB.g36, ite_self]
  have hng : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 groupsS groupsS) (.lit 0)).eval ((c69 L).envAt k g st.data) = b →
      b = decide (x.y.gs.length = 0) := fun {b} hb ↦ by
    rw [← hb, ev_eq]
    show decide (BinOp.apply .and .W64 (groupsS.eval _) (groupsS.eval _) = _) = _
    rw [and_self_eq, egs]
    refine decide_eq_decide.mpr ⟨fun e ↦ ofNat_inj hL64 (by decide) e, fun e ↦ by rw [e]; rfl⟩
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.w69 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have h0 : x.y.gs.length = 0 := of_decide_eq_true (hng hc.1).symm
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf [] ((c69 L).envAt k g st.data)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1
      (edge_lim C.ok_w69_none.1) fun j _ _ ↦ rfl
    refine .done _ (.inl ⟨_, edge (B := c15 L) hA hm hpc C.ok_w69_none (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨{ hB' with t1 := hI.t1, t2 := hI.t2, g50 := hI.g50 }, x.y.bufAt_nextTask hI.t1 ?_⟩⟩)
    rw [h0]
    exact buffer_congr hb hbuf
  · rintro st1 ⟨-, hc, -⟩
    have hc' : BinOp.apply .and .W64 (g 51) (g 51) = BitVec.ofNat 64 0 := of_decide_eq_true ((ev_eq _ _ _).symm.trans hc.1)
    rw [hI.g51] at hc'
    exact absurd hc' (by decide)
  · rintro st1 ⟨hm, hc, hpc⟩
    have h0 : 0 < x.y.gs.length := Nat.pos_of_ne_zero (of_decide_eq_false (hng hc.2.1).symm)
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf (σGroups L) ((c69 L).envAt k g st.data)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1
      (edge_lim C.ok_w69.1) fun j h1 h2 ↦ by interval_cases j <;> rfl
    have g40 : gOf (σGroups L) ((c69 L).envAt k g st.data) 40 = x.y.gp := hB.g35
    refine .done _ (.inr ⟨h0, _, edge (B := c98 L) hA hm hpc C.ok_w69 (fun _ h ↦ .inl h) ?_ ?_ rfl
      ⟨{ hB' with t1 := hI.t1, t2 := hI.t2, g50 := hI.g50, g51 := hI.g51, g52 := hI.g52, hG := h0, g45 := rfl, g53 := egs, g54 := ?_, g55 := ?_ },
        ?_, buffer_congr hb hbuf⟩⟩)
    · have hg := h.env.groups.1
      refine h.freshRo (hA.fixed.of_low fun j hj ↦ by interval_cases j <;> rfl) hB' (j := 40) (n := 24) rfl rfl rfl (by decide)
        (by rw [g40]; unfold NoWrap; omega) fun i hi ↦ ?_
      rw [g40]
      exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_ofNat (by omega) (by omega))))))))))
    · intro q hq
      rw [List.mem_singleton.mp hq]
      show BinOp.apply .add .W64 (g 35) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 0)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g 35 + BitVec.ofInt 64 0
      rw [entry_val]
      rfl
    · show BinOp.apply .add .W64 (g 52) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (g 51) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 (L.K + 8))) = _
      rw [hI.g51, hI.g52, end_val h]
    · show BinOp.apply .shl .W64 (g 50) (BitVec.ofNat 64 9) = _
      rw [hI.g50, shl_val _ (by decide), Nat.mul_comm]; rfl
    · rw [g40]
      exact (BitVec.add_zero _).symm

end

end ProverX64V3Clmul.KeccakGkr.StepSums
