module

public import ProverAsm.Layout.X64.Build.S3.Facts
public import ProverAsm.Layout.X64.Build.S3.Walks
public import ProverAsm.Layout.X64.Build.Stops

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

set_option Elab.async false

public section

section
variable [Host] {E : Env} {lf : Leaf} {x : Sym} {b : Bool} {l n : Nat}

/-- `steps ≤ x` as the conditional jump leaves it. -/
theorem leCond_eval (hc : AllOf (fun p : SBool × Bool ↦ p.1.eval E = p.2) lf.conds) (h : leCond lf x b = true) :
    (E.vars 96).toNat ≤ (x.eval E).toNat ↔ b = true := by
  unfold leCond at h
  generalize hv : x.eval E = v
  have key : (E.vars 96).toNat ≤ v.toNat ↔ (CmpOp.apply .ult .W64 (E.vars 96) v || CmpOp.apply .eq .W64 (E.vars 96) v) =
      true := by
    simp only [CmpOp.apply, low_W64, Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj,
        Width.bits]
    omega
  rw [key]
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have := mem_of_allOf hc (List.contains_iff_mem.1 h)
    have : (!CmpOp.apply .ult .W64 (E.vars 96) (x.eval E) && !CmpOp.apply .eq .W64 (E.vars 96) (x.eval E)) = !b := this
    rw [hv] at this
    generalize CmpOp.apply .ult .W64 (E.vars 96) v = p at this ⊢
    generalize CmpOp.apply .eq .W64 (E.vars 96) v = r at this ⊢
    revert this
    cases p <;> cases r <;> cases b <;> decide
  · have := mem_of_allOf hc (List.contains_iff_mem.1 h)
    have : (CmpOp.apply .ult .W64 (E.vars 96) (x.eval E) || CmpOp.apply .eq .W64 (E.vars 96) (x.eval E)) = b := this
    rw [hv] at this
    rw [this]

/-- `50 << log`. -/
theorem fifty_eval (h : E.vars 93 = BitVec.ofNat 64 l) (hl : l ≤ 58) : (Sym.bin .shl .W64 (.lit 50) (.var 93)).eval E =
    BitVec.ofNat 64 (50 * 2 ^ l) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 l) = l := by
    have : ∀ l : Fin 59, shiftCount .W64 (BitVec.ofNat 64 l.val) = l.val := by decide +kernel
    exact this ⟨l, by omega⟩
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (E.vars 93) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rfl

/-- **What is left of `q_keccak`'s window**, in whole slots. -/
theorem rest0_eval (h93 : E.vars 93 = BitVec.ofNat 64 l) (h96 : E.vars 96 = BitVec.ofNat 64 (2 ^ l)) (hl : l ≤ 58)
    (hn : n < 2 ^ 64)
    (hw : (Sym.load rWin 88 8).eval E = BitVec.ofNat 64 n) (hle : 50 * 2 ^ l ≤ n) :
    (rest0.eval E).toNat = (n - 50 * 2 ^ l) / 2 ^ l * 2 ^ l := by
  show (BinOp.apply .and .W64 (BinOp.apply .sub .W64 ((Sym.load rWin 88 8).eval E)
      ((Sym.bin .shl .W64 (.lit 50) (.var 93)).eval E))
    (UnOp.apply .neg .W64 (E.vars 96))).toNat = _
  rw [hw, fifty_eval h93 hl, h96]
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [show -BitVec.ofNat 64 (2 ^ l) = 0#64 - BitVec.ofNat 64 (2 ^ l) by simp, and_neg_pow _ (by omega)]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64}
    {sc
    : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {Stp : MachineState → Prop} [PanicOk Stp a]

/-- **After the windows' walk**: the loop at slot `k`, its end, or a stop. -/
@[expose] def AfterW (Stp : MachineState → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (g0 : Nat → BitVec 64) (d0 : DataMem) (k : Nat) (st : MachineState) : Prop :=
  (k < 49 ∧ ∃ g, AtT cd m0 (c1781 k) (PW cold rt S σ0 T pool wp cell sc a cd tb m0 (XL a k) k) g st ∧ Kp g0 d0 g st.data.dmem) ∨
    (∃ g, AtT cd m0 c1790 (PW cold rt S σ0 T pool wp cell sc a cd tb m0 (fun _ qk ↦ k = nSp (stepsOf a) qk) k) g st ∧ Kp g0 d0 g st.data.dmem) ∨
    Stp st

omit [Host] in
theorem tgtW_plain {i : Nat} {t : Tgt} (h : tgtW k i = some t) : t.na = [] ∧ t.nb = [] ∧ t.e.res = [] ∧ t.e.resM = [] :=
    by
  unfold tgtW at h
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- **To a cut of the windows' walks**, `k` slots handed out there. -/
theorem wins_to (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtT cd m0 A P g st) (hrs : A.rs = rsE) (hB : BaseK (threadsOf cold T) cd a tb
        (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    {σ : RtState} {ba : BufAddrs}
    {b : Bufs} {wins w0 : Array Win} (hsp : splitStack (bufs0 (g 94).toNat (stepsOf a)) a.stackLayout.placements = some
    (b, wins)) (hsz : wins.size = nCols)
    (hle : qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len)
    (hP : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ st.data)
    (hb : BufMem σ0 m0 a g ba b w0 σ st.data) {lf : Leaf} {st1 : MachineState} (hl : lf.Holds (A.envAt cd g st.data) cd
    st1) {t : Tgt}
    (ht : tgtW k t.e.B.i = some t) (hs : lf.stop = .at t.e.B.i) (hok : edgeT A lim3 t lf.S = true)
    (ho : oldTo 200 A (tgtW k) lf = true)
    {f : Nat → Option (Sym × Sym)} (hf : winsLeaf lf.S f = true)
    (hc : ∀ c < nCols, match f c with
      | some (p, n) => (n.eval (A.envAt cd g st.data)).toNat =
          ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k).getD c Win.empty).len ∧
          (((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k).getD c Win.empty).len ≠ 0 →
              p.eval (A.envAt cd g st.data) =
            ba.at ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k).getD c Win.empty).buf +
              BitVec.ofNat 64 (8 * ((winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k).getD c
                  Win.empty).off))
      | none => (winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k).getD c Win.empty = w0.getD c
          Win.empty)
    (hk : k ≤ nSp (stepsOf a) (wins.getD 5 Win.empty)) {X : (Nat → BitVec 64) → Win → Prop}
    (h204 : gOf (σB t.e lf.S) (A.envAt cd g st.data) 204 = g 95 + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off))
    (hX : X (gOf (σB t.e lf.S) (A.envAt cd g st.data)) (wins.getD 5 Win.empty)) :
    AtT cd m0 t.e.B (PW cold rt S σ0 T pool wp cell sc a cd tb m0 X k) (gOf (σB t.e lf.S)
        (A.envAt cd g st.data)) st1 ∧ Kp g st.data.dmem (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st1.data.dmem := by
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hs] at hpc
  obtain ⟨n1, n2, n3, n4⟩ := tgtW_plain ht
  obtain ⟨h1, h2⟩ := oldTo_spec ho (.inl hs) ht
  rw [n3, n4] at h1
  have he : ∀ j < 200, gOf (σB t.e lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low h2 _ hj
  have hw : writesWithin lf.S lim3 = true := by
    simp only [edgeT, Bool.and_eq_true, Bool.or_eq_true] at hok
    have h2 : edgeOk2 (σB t.e lf.S) A t.e.B (pB (σB t.e lf.S) [] A t.e.B) lf.S lim3 = true :=
        hok.1.elim edgeOk2_of_edgeOkF id
    simp only [edgeOk2, Bool.and_eq_true] at h2
    exact h2.1.1.2
  obtain ⟨r1, r2, r3, r4⟩ := wins_edge h hS8 hA hrs hB hP hb (split_size hsp) hm hw he hf (by rw [winsK_size, winsV_size, hsz]) hc
  refine ⟨hA.edge hm hpc hok (fresh2_none h1) (fun q hq ↦ by rw [n1] at hq; exact absurd hq List.not_mem_nil)
    (fun q hq ↦ by rw [n2] at hq; exact absurd hq List.not_mem_nil) fun _ _ _ ↦ ?_, r4⟩
  exact ⟨r1, b, wins, by rw [he 94 (by omega)]; exact hsp, hsz, hle, hk, by rw [he 95 (by omega)]; exact h204, hX, σ,
      ba, r2, r3⟩

end

end

end ProverAsm.Layout.X64.Build.S3
