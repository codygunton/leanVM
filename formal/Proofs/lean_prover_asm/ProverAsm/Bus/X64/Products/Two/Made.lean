module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Two.Model
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Two.Walks
import ProverAsm.Bus.X64.Products.Two.Cuts
import all ProverAsm.Bus.X64.Products.Two.Cuts
import all ProverAsm.Bus.X64.Products.Two.Model
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.FrameCopy
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import all ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# A step of two levels: the three trees' first states (2039 to 2332)

- `Made`: a tree's state as `LayerState::new` writes it.
- `start`: from 2039 to the first tree's code. `state_next`, `state_last`: a tree's state is written.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Products.Roots
open ProverAsm.Bus.X64.Products.Begin (add64 mul64 ofNat_word sub_ofNat eq64 ult64)
open ProverAsm.Bus.X64.Products.Round (shl_apply)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The thirteen words of a new state, with its `n` scalars in the buffer `V` and the width `w`. -/
public def madeN (V : Buf) (n w : Nat) : List Nat := [V.cap, V.ptr.toNat, n, 0, 64, 0, 0, 64, 0, 0, 8, 0, w]

/-- **A tree's state as `LayerState::new` writes it**, at the word `o` of the frame, with the width `w`: the words `madeN`, and the scalars with the ones after them. -/
public structure Made (m0 : MachineData) (o w : Nat) (V : Buf) (xs : List E) (m : MachineData) : Prop where
  hdr : ∀ i < 13, FW m0 m (o + 8 * i) ((madeN V (xs.length + pad xs.length) w).getD i 0)
  es : EsAt m.dmem V.ptr (xs ++ List.replicate (pad xs.length) 1)
  le : xs.length + pad xs.length ≤ V.cap
  small : V.cap < 2 ^ 59
  ne : V.ptr ≠ 0
  aligned : V.ptr.toNat % 8 = 0

/-- The number of the level. -/
theorem less_eval [Kraken.Labels] {env : Env} {n : Nat} (h2 : 2 ≤ n) (h : env.vars 23 = BitVec.ofNat 64 n) : lessS.eval env = BitVec.ofNat 64 (n - 2) := by
  show BinOp.add.apply .W64 (env.vars 23) (BitVec.ofNat 64 18446744073709551614) = _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [h, add64, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 18446744073709551614 = 0#64 by decide, BitVec.add_zero]

theorem trip_eval [Kraken.Labels] {env : Env} {n : Nat} (h2 : 2 ≤ n) (h : env.vars 23 = BitVec.ofNat 64 n) : tripS.eval env = BitVec.ofNat 64 (3 * (n - 2)) := by
  show BinOp.add.apply .W64 (lessS.eval env) (BinOp.mul.apply .W64 (lessS.eval env) (BitVec.ofNat 64 2)) = _
  rw [less_eval h2 h, mul64, ← BitVec.ofNat_mul, add64, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

/-- The bounds check passes. -/
theorem over_eval [Kraken.Labels] {env : Env} {n v D : Nat} (h2 : 2 ≤ n) (hn : n ≤ D) (hD : D < 2 ^ 63) (h : env.vars 23 = BitVec.ofNat 64 n) (hv : env.vars v = BitVec.ofNat 64 (D + 1)) : (overC v).eval env = false := by
  show (!CmpOp.ult.apply .W64 (lessS.eval env) (env.vars v)) = false
  rw [less_eval h2 h, hv, ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_true (by omega)]
  rfl

theorem rows_eval [Kraken.Labels] {env : Env} {n D : Nat} (hn : n ≤ D) (h : env.vars 23 = BitVec.ofNat 64 n) (h' : env.vars 26 = BitVec.ofNat 64 D) : rowsS.eval env = BitVec.ofNat 64 (D - n) := by
  show BinOp.sub.apply .W64 (env.vars 26) (env.vars 23) = _
  rw [h, h', sub_ofNat hn]

theorem wid_eval [Kraken.Labels] {env : Env} {n D : Nat} (hn : n ≤ D) (hD : D ≤ 56) (h : env.vars 23 = BitVec.ofNat 64 n) (h' : env.vars 26 = BitVec.ofNat 64 D) : widS.eval env = BitVec.ofNat 64 (2 ^ (D - n)) := by
  show BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (rowsS.eval env) = _
  rw [rows_eval hn h h', shl_apply _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl, Nat.one_shiftLeft]

/-- The words of a new state from the terms of the walk. -/
theorem made_words [Kraken.Labels] {m0 : MachineData} {d : DataMem} {env : Env} {t n w : Nat} {V : Buf} {wS : Sym} (hw : w < 2 ^ 64) (hn : n < 2 ^ 64) (hc : V.cap < 2 ^ 64) (e1 : env.vars 24 = BitVec.ofNat 64 V.cap) (e2 : env.vars 25 = V.ptr)
    (e3 : env.vars 20 = BitVec.ofNat 64 n) (e4 : wS.eval env = BitVec.ofNat 64 w) (h : AllOf (fun x : Nat × Sym ↦ WordAt d (gf m0 x.1) 8 (x.2.eval env).toNat) (madeW t wS)) :
    ∀ i < 13, WordAt d (gf m0 (672 + 104 * t + 8 * i)) 8 ((madeN V n w).getD i 0) := fun i hi ↦ by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := h
  have k0 : WordAt d (gf m0 (672 + 104 * t)) 8 V.cap := word_nat hc (by rw [← e1]; exact h0)
  have k1 : WordAt d (gf m0 (672 + 104 * t + 8)) 8 V.ptr.toNat := by rw [← e2]; exact h1
  have k2 : WordAt d (gf m0 (672 + 104 * t + 16)) 8 n := word_nat hn (by rw [← e3]; exact h2)
  have k12 : WordAt d (gf m0 (672 + 104 * t + 96)) 8 w := word_nat hw (by rw [← e4]; exact h12)
  interval_cases i
  exacts [k0, k1, k2, h3, h4, h5, h6, h7, h8, h9, h10, h11, k12]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {B : Bufs}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
/-- The three trees' codes, and the ranges that they write. -/
theorem stays_two : stays [(128, 136), (488, 512), (2584, 2592)] wantsT = true ∧ ∀ t < 3, stays (madeL t) (wantsJ t) = true ∧ ((wantsT ++ wantsJ t).all fun w ↦ w.wrR.isEmpty) = true := by decide +kernel

/-- **From 2039 to the first tree's code.** -/
theorem start (H : Home') (hp : Placed productsCode k) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hL : within [(128, 136), (488, 512), (2584, 2592)] L = true) {n c a b q : Nat} (h2 : 2 ≤ n) (hn : n ≤ g.D) (hD : g.D ≤ 56)
    (hb : reg st.data .rbx = BitVec.ofNat 64 b) (hb' : b < 2 ^ 64) (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (h80 : FW m0 st.data 80 c) (h32 : FW m0 st.data 32 a) (h2640 : FW m0 st.data 2640 (g.D + 1)) (h2632 : FW m0 st.data 2632 q)
    (hpc : st.pc = Host.addrOf (k + 2039)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 2053) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [(128, 136), (488, 512), (2584, 2592)] st.data.dmem st'.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) → reg st'.data .rax = BitVec.ofNat 64 q → reg st'.data .r15 = BitVec.ofNat 64 (3 * (n - 2)) → FW m0 st'.data 128 n → FW m0 st'.data 488 c → FW m0 st'.data 496 a →
      FW m0 st'.data 504 b → FW m0 st'.data 2584 (n - 2) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ h.2 ▸ wordOf_lt_pow _ _ 8
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 c, BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 n, BitVec.ofNat 64 (g.D + 1), BitVec.ofNat 64 q]
  have hrs : atTake.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P.want H (psIn g m0) hp (c := (0, 0)) t_ok (List.all_eq_true.mpr fun w hw ↦ by
      have := List.all_eq_true.mp stays_two.1 w hw
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
      exact this.imp_right fun h ↦ ⟨h.1, within_trans h.2 hL⟩) hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (.inl (by decide)) (fun w hw' p hp' ↦ ?_) hs ⟨fun st1 G hs1 _ ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [atTake, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hb, h14]
  · simp only [atTake, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    exacts [frame_in H hrs (.ofNat h80), frame_in H hrs (.ofNat h32), frame_in H hrs (.ofNat h2640), frame_in H hrs (.ofNat h2632)]
  · simp only [wantsT, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hp'
  · exact absurd (G.conds.1.symm.trans (over_eval h2 hn (by omega) rfl rfl)) (by decide)
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    exact cont st1 (G.stop _ rfl) P1 f1 (fun q hq ↦ q1 q hq fun h ↦ absurd rfl h) r1.1 (r1.2.1.trans (trip_eval h2 rfl)) (word_nat (by omega) w1.1) (word_nat (lt h80) w1.2.1) (word_nat (lt h32) w1.2.2.1) (word_nat hb' w1.2.2.2.1)
      (word_nat (by omega) (by rw [← less_eval (env := atTake.envAt k (ghosts m0 vs) st.data) h2 rfl]; exact w1.2.2.2.2.1)) hs1

/-- What the code from `atJ` reads. -/
structure AtJ (g : ProductsArgs) (m0 : MachineData) (t n len q : Nat) (V : Buf) (m : MachineData) : Prop where
  cap : FW m0 m 1472 V.cap
  ptr : FW m0 m 1480 V.ptr.toNat
  len : reg m (new t).rR = BitVec.ofNat 64 len
  left : FW m0 m 128 n
  depth : FW m0 m 120 g.D
  r15 : t < 2 → reg m .r15 = BitVec.ofNat 64 (3 * (n - 2)) ∧ FW m0 m (2664 + 24 * t) (g.D + 1) ∧ FW m0 m (2656 + 24 * t) q
  rdi : t ≠ 0 → reg m .rdi = BitVec.ofNat 64 (2 ^ (g.D - n))
  r14 : t = 2 → reg m .r14 = BitVec.ofNat 64 n

/-- **A tree's state is written**: the run comes to the code for the next tree, or to the call of `memcpy`. -/
theorem state (H : Home') (hp : Placed productsCode k) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {t : Nat} (ht : t < 3) (hL : within (madeL t) L = true) {n len q : Nat} {V : Buf} (h2 : 2 ≤ n) (hn : n ≤ g.D) (hD : g.D ≤ 56)
    (hlen : len < 2 ^ 64) (A : AtJ g m0 t n len q V st.data) (hpc : st.pc = Host.addrOf (k + (new t).j)) (hs : Reaches s0 st)
    (next : t < 2 → ∀ st', st'.pc = Host.addrOf (k + (new (t + 1)).h) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 (madeL t) st.data.dmem st'.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) → (∀ i < 13, FW m0 st'.data (672 + 104 * t + 8 * i) ((madeN V len (2 ^ (g.D - n))).getD i 0)) → reg st'.data .rax = BitVec.ofNat 64 q →
      reg st'.data .r15 = BitVec.ofNat 64 (3 * (n - 2)) → reg st'.data .rdi = BitVec.ofNat 64 (2 ^ (g.D - n)) → (t = 1 → reg st'.data .r14 = BitVec.ofNat 64 n) → (t = 0 → FW m0 st'.data 2288 (g.D - n)) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (last : t = 2 → ∀ st', st'.pc = Kraken.label! "memcpy" → retOf st'.data = Host.addrOf (k + 2332) → Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st'.data → FrSame m0 (madeL t) st.data.dmem st'.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) → (∀ i < 13, FW m0 st'.data (672 + 104 * t + 8 * i) ((madeN V len (2 ^ (g.D - n))).getD i 0)) → reg st'.data .rdi = gf m0 1808 →
      reg st'.data .rsi = gf m0 672 → reg st'.data .rdx = BitVec.ofNat 64 312 → reg st'.data .r14 = BitVec.ofNat 64 n → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsy : "memcpy" ∈ runtimeSyms := by decide +kernel
  have hw : 2 ^ (g.D - n) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc : V.cap < 2 ^ 64 := A.cap.2 ▸ wordOf_lt_pow _ _ 8
  let vs : List (BitVec 64) := [gotAddr "memcpy", 0, BitVec.ofNat 64 len, BitVec.ofNat 64 (3 * (n - 2)), BitVec.ofNat 64 (2 ^ (g.D - n)), BitVec.ofNat 64 n, BitVec.ofNat 64 V.cap, V.ptr, BitVec.ofNat 64 g.D, BitVec.ofNat 64 (g.D + 1), BitVec.ofNat 64 q]
  have hrs : (atJ t).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "memcpy", 8)] := rfl
  have hws : ∀ w ∈ wantsJ t, w.wrR = [] := fun w hw ↦ List.isEmpty_iff.mp (List.all_eq_true.mp (stays_two.2 t ht).2 w (List.mem_append_right _ hw))
  refine P.want H (psIn g m0) hp (c := (0, 0)) (j_ok t ht) (List.all_eq_true.mpr fun w hw ↦ by
      have := List.all_eq_true.mp (stays_two.2 t ht).1 w hw
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
      exact this.imp_right fun h ↦ ⟨h.1, within_trans h.2 hL⟩) hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact base_at (i := 0) hrs rfl) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (bounds_ok H hrs (bs := [(1472, 16), (1216, 16), (672, 16)]) (by decide)) (.inl (List.all_eq_true.mpr fun w hw ↦ List.isEmpty_iff.mpr (hws w hw))) (fun w hw' p hp' ↦ by rw [hws w hw'] at hp'; cases hp') hs ?_
  · simp only [atJ, List.cons_append, List.nil_append, List.mem_cons] at hp'
    rcases hp' with rfl | rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact A.len
    · interval_cases t
      · rw [List.mem_singleton.mp hp']; exact (A.r15 (by decide)).1
      · rcases List.mem_cons.mp hp' with rfl | hp'
        · exact (A.r15 (by decide)).1
        · rw [List.mem_singleton.mp hp']; exact A.rdi (by decide)
      · rcases List.mem_cons.mp hp' with rfl | hp'
        · exact A.r14 rfl
        · rw [List.mem_singleton.mp hp']; exact A.rdi (by decide)
  · simp only [atJ, List.cons_append, List.nil_append, List.mem_cons] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | hw'
    · rw [base_at (i := 0) hrs rfl, BitVec.add_zero]; exact got_label P.kept hsy
    · exact frame_in H hrs (.ofNat A.cap)
    · exact frame_in H hrs (.of A.ptr rfl)
    · exact frame_in H hrs (.ofNat A.left)
    · exact frame_in H hrs (.ofNat A.depth)
    · by_cases h : t < 2
      · rw [ite_eq_left h] at hw'
        obtain ⟨-, w1, w2⟩ := A.r15 h
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact frame_in H hrs (.ofNat w1)
        · rw [List.mem_singleton.mp hw']; exact frame_in H hrs (.ofNat w2)
      · rw [ite_eq_right h] at hw'; cases hw'
  · by_cases h : t = 2
    · subst h
      refine ⟨fun st1 G hs1 hlv ↦ ?_, trivial⟩
      obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
      have hst := G.stop _ rfl
      exact last rfl st1 hst.1 hst.2 P1 f1 (fun q hq ↦ q1 q hq fun h ↦ absurd rfl h) (made_words hw hlen hc rfl rfl rfl rfl w1) (r1.1.trans (frame_ptr H hrs 1808)) (r1.2.1.trans (frame_ptr H hrs 672)) r1.2.2.1 r1.2.2.2.1 hs1
    · rw [wantsJ, ite_eq_right h]
      refine ⟨fun st1 G hs1 _ ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
      · exact absurd (G.conds.1.symm.trans (over_eval h2 hn (by omega) rfl rfl)) (by decide)
      obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
      have ew : ∀ {env : Env}, env.vars 22 = BitVec.ofNat 64 (2 ^ (g.D - n)) → env.vars 23 = BitVec.ofNat 64 n → env.vars 26 = BitVec.ofNat 64 g.D → (if t = 0 then widS else .var 22 : Sym).eval env = BitVec.ofNat 64 (2 ^ (g.D - n)) := fun {env} e1 e2 e3 ↦ by
        split
        · exact wid_eval hn hD e2 e3
        · exact e1
      refine next (by omega) st1 (G.stop _ rfl) P1 f1 (fun q hq ↦ q1 q hq fun h ↦ absurd rfl h) (made_words hw hlen hc rfl rfl rfl (ew rfl rfl rfl) (allOf_of_forall fun x hx ↦ mem_of_allOf w1 (List.mem_append_left _ hx))) r1.1 r1.2.1
        (r1.2.2.1.trans (ew rfl rfl rfl)) (fun h1 ↦ ?_) (fun h0 ↦ ?_) hs1
      · exact mem_of_allOf r1 (a := (.r14, .var 23)) (List.mem_append_right _ (by rw [ite_eq_left h1]; exact List.mem_singleton_self _))
      · have := mem_of_allOf w1 (a := (2288, rowsS)) (List.mem_append_right _ (by rw [ite_eq_left h0]; exact List.mem_singleton_self _))
        exact word_nat (by omega) (by rw [← rows_eval (env := (atJ t).envAt k (ghosts m0 vs) st.data) hn rfl rfl]; exact this)

end

#guard_axioms start
#guard_axioms state

end ProverAsm.Bus.X64.Products.Two
