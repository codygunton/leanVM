module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Quads
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The sum of two forms' coefficients, whole

`Words9`: a form's nine words in the frame. `sum`: from the return of the new form's `scaled` to the free of its coefficients, each element of the running form is the sum.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **The words `v` of the frame** from offset `o`. -/
def FrWords (m0 : MachineData) (d : DataMem) (o : Nat) (v : List (BitVec 64)) : Prop := ∀ i < v.length, WordAt d (fr m0 (o + 8 * i)) 8 (v.getD i 0).toNat

end

public section

/-- Words of the frame, for a template. -/
theorem fws_in [Kraken.Labels] {m0 : MachineData} {d : DataMem} {E : Env} : ∀ {v : List (BitVec 64)} {o g : Nat}, FrWords m0 d o v → (∀ i < v.length, E.vars (g + i) = v.getD i 0) →
    AllOf (fun w ↦ WordAt d (place m0 E w) w.n (w.v.eval E).toNat) (fws o g v.length)
  | [], _, _, _, _ => trivial
  | x :: v, o, g, h, hv => by
    refine ⟨?_, fws_in (o := o + 8) (g := g + 1) (fun i hi ↦ ?_) fun i hi ↦ ?_⟩
    · show WordAt d (fr m0 o) 8 (E.vars g).toNat
      rw [show E.vars g = x from hv 0 (Nat.zero_lt_succ _)]
      exact h 0 (Nat.zero_lt_succ _)
    · rw [show o + 8 + 8 * i = o + 8 * (i + 1) by omega]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    · rw [show g + 1 + i = g + (i + 1) by omega]
      exact hv (i + 1) (Nat.succ_lt_succ hi)

/-- Words of the frame, from a leaf. -/
theorem fws_out [Kraken.Labels] {m0 : MachineData} {d : DataMem} {E : Env} : ∀ {v : List (BitVec 64)} {o g : Nat}, AllOf (fun w ↦ WordAt d (place m0 E w) 8 (w.v.eval E).toNat) (fws o g v.length) → (∀ i < v.length, E.vars (g + i) = v.getD i 0) →
    FrWords m0 d o v
  | [], _, _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | x :: v, o, g, h, hv => fun i hi ↦ by
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      have h1 : WordAt d (fr m0 o) 8 (E.vars g).toNat := h1
      rw [show E.vars g = x from hv 0 (Nat.zero_lt_succ _)] at h1
      exact h1
    | succ i =>
      have := fws_out (v := v) (o := o + 8) (g := g + 1) h2 (fun i hi ↦ by
        rw [show g + 1 + i = g + (i + 1) by omega]
        exact hv (i + 1) (Nat.succ_lt_succ hi)) i (Nat.lt_of_succ_lt_succ hi)
      rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega]
      exact this

theorem allOf_append {α : Type} {P : α → Prop} {l1 l2 : List α} (h1 : AllOf P l1) (h2 : AllOf P l2) : AllOf P (l1 ++ l2) :=
  allOf_of_forall fun _ h ↦ (List.mem_append.mp h).elim (mem_of_allOf h1) (mem_of_allOf h2)

theorem FrWords.keep {m0 : MachineData} {d d' : DataMem} {o : Nat} {v : List (BitVec 64)} {L : List (Nat × Nat)} (h : FrWords m0 d o v) (hf : FrSame m0 L d d') (hc : clear L o (8 * v.length) = true) (ho : o + 8 * v.length ≤ 2888) :
    FrWords m0 d' o v := fun i hi ↦ (h i hi).of_agree fun j hj ↦ by
  have := hf.byte (i := 8 * i + j) hc ho (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← fr_add] at this

theorem isZ_iff [Kraken.Labels] {E : Env} {v : Sym} {t : Bool} (h : (isZ v).eval E = t) : t = true ↔ v.eval E = 0 := by
  refine (bv_eq64 h).trans ?_
  show BitVec.setWidth 64 (BitVec.setWidth 64 (v.eval E) &&& BitVec.setWidth 64 (v.eval E)) = 0#64 ↔ _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.and_self]
  rfl

theorem ult_iff [Kraken.Labels] {E : Env} {u v : Sym} {t : Bool} (h : (SBool.cmp .ult .W64 u v).eval E = t) : t = true ↔ (u.eval E).toNat < (v.eval E).toNat := by
  rw [← h]
  show BitVec.ult (BitVec.setWidth 64 _) (BitVec.setWidth 64 _) = true ↔ _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ult, decide_eq_true_iff]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {b : Bool} {a : BitVec 64} {x y : Nat → Nat → BitVec 64} {n : Nat} {za zb : Nat} {t p kk cap buf pcap pbuf plen l0 l1 l2 : BitVec 64}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The sum of the coefficients**, from the return of the new form's `scaled`. `d0` is the memory where the loops start. -/
theorem sum (hpl : Placed peCode k) (hpc : st.pc = Host.addrOf (k + at2 b 4983 5125)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st)
    (r1 : reg st.data .r15 = t) (r2 : reg st.data .rbp = p) (r3 : b = true → reg st.data .rbx = kk) (F : FrWords m0 st.data.dmem 1344 [cap, buf, BitVec.ofNat 64 n, pcap, pbuf, plen, l0, l1, l2])
    (w1 : WordAt st.data.dmem (fr m0 336) 8 (BitVec.ofNat 64 n).toNat) (w2 : WordAt st.data.dmem (fr m0 328) 8 a.toNat) (hcap : cap ≠ 18446744073709551615#64) (hn : n < 2 ^ 60) (B : Bufs own a buf za zb n)
    (hx : ∀ e < n, ∀ j < 3, WordAt st.data.dmem (limbAt a e j) 8 (x e j).toNat) (hy : ∀ e < n, ∀ j < 3, WordAt st.data.dmem (limbAt buf e j) 8 (y e j).toNat)
    (cont : ∀ st' d0, st'.pc = Host.addrOf (k + at2 b 5069 5210) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Adding S m0 ⟨t, p, kk, cap, buf, plen, l0, l1, l2⟩ b a x y n d0 n st'.data →
      FrSame m0 sumW st.data.dmem d0 → (∀ q, ¬ scratchRet m0 S q → d0.get? q = st.data.dmem.get? q) → WordAt d0 (fr m0 112) 8 pcap.toNat → WordAt d0 (fr m0 192) 8 pbuf.toNat → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let c : Car := ⟨t, p, kk, cap, buf, plen, l0, l1, l2⟩
  let gs : List (BitVec 64) := [t, p, kk, BitVec.ofNat 64 n, a, 0, 0, 0, 0, 0, 0, 0, cap, buf, BitVec.ofNat 64 n, pcap, pbuf, plen, l0, l1, l2]
  have ha := B.ha
  have hb := B.hb
  obtain ⟨-, wa, -, -, -, -⟩ := own_live h B.fst
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h B.snd
  have sub : ∀ {p : BitVec 64} {z : Nat}, NoWrap p z → 24 * n ≤ z → ∀ e < n, ∀ j < 3, ∀ i < 8, InRange p z (limbAt p e j + BitVec.ofNat 64 i) := fun {p z} hw hz e he j hj i hi ↦ by
    have hw' : p.toNat + z ≤ 2 ^ 64 := hw
    refine (inRange_iff hw).mpr ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  -- a leaf that stays in the function starts the loops
  have start : ∀ {E : Env} {conds rs : List _} {st1 : MachineState} {i : Nat}, Got S m0 [] E k (here i conds rs sumK sumW carV) st.data.dmem s0 st1 → c.In b st1.data → E.vars 33 = pcap → E.vars 34 = pbuf →
      (∀ st', st'.pc = Host.addrOf (k + at2 b 5069 5210) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Adding S m0 c b a x y n st1.data.dmem n st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') ∧
        Adding S m0 c b a x y n st1.data.dmem 0 st1.data := fun {E conds rs st1 i} G hc e1 e2 ↦ by
    have hoff : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ G.off q hq fun p hp h1 ↦ by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
    refine ⟨fun st' h1 h2 h3 h4 ↦ cont st' st1.data.dmem h1 h2 h3 G.frame hoff ?_ ?_ h4, hc, fun e he j hj ↦ ?_, fun e he j hj ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    · have : WordAt st1.data.dmem (fr m0 112) 8 (E.vars 33).toNat := G.words.1
      rwa [e1] at this
    · have : WordAt st1.data.dmem (fr m0 192) 8 (E.vars 34).toNat := G.words.2.1
      rwa [e2] at this
    · rw [ite_eq_right (Nat.not_lt_zero e)]
      exact (hx e he j hj).of_agree fun i hi ↦ hoff _ (h.own_stk H B.fst (sub wa ha e he j hj i hi))
    · exact (hy e he j hj).of_agree fun i hi ↦ hoff _ (h.own_stk H B.snd (sub wb hb e he j hj i hi))
  have small : ∀ {E : Env} {conds : List _} {st1 : MachineState}, Got S m0 [] E k (here (at2 b 5050 5191) conds (carR b ++ [(.rax, .var 22), (.rcx, .var 32), (.rdx, .var 31), (.rsi, .var 22)]) sumK sumW carV) st.data.dmem s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st1.data → (∀ i, E.vars i = ghosts m0 gs i) → n ≠ 0 → Eventually (step1 Host.exe) R st1 := fun {E conds st1} G hk hv h0 ↦ by
    have ok := Car.In.of (c := c) ⟨hv _, hv _, hv _, hv _, hv _, hv _, hv _⟩ ⟨hv _, hv _⟩ G.regs G.vregs
    obtain ⟨cont', A⟩ := start G ok.1 (hv _) (hv _)
    obtain ⟨g1, g2, g3, g4, -⟩ := ok.2
    exact rest H hpl B cont' (m := 0) (by omega) G.pc hk A G.reach (g1.trans (hv _)) (g2.trans (hv _)) (g3.trans ((hv _).trans (BitVec.add_zero _).symm)) (g4.trans ((hv _).trans (BitVec.add_zero _).symm))
  have big : ∀ {E : Env} {conds : List _} {st1 : MachineState}, Got S m0 [] E k (here (at2 b 5035 5176) ((.cmp .ult .W64 less1 (.lit 3), false) :: conds)
      (carR b ++ [(.rax, .var 22), (.r9, .lit 0), (.r10, fours), (.r8, fours), (.rdi, ad less1 (.lit 1)), (.rcx, .var 32), (.rdx, ad bytes4 (.var 31)), (.rsi, ad (.var 22) bytes4)]) sumK sumW carV) st.data.dmem s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st1.data → (∀ i, E.vars i = ghosts m0 gs i) → n ≠ 0 → Eventually (step1 Host.exe) R st1 := fun {E conds st1} G hk hv h0 ↦ by
    have ok := Car.In.of (c := c) ⟨hv _, hv _, hv _, hv _, hv _, hv _, hv _⟩ ⟨hv _, hv _⟩ G.regs G.vregs
    obtain ⟨cont', A⟩ := start G ok.1 (hv _) (hv _)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := ok.2
    have hv32 : E.vars 32 = BitVec.ofNat 64 n := hv 32
    have e1 := less1_eval hv32 (by omega) (by omega)
    have e4 := fours_eval hv32 (by omega) (by omega)
    have eb := bytes4_eval hv32 (by omega) (by omega)
    have h3 : 4 ≤ n := by
      have h1 := (not_congr (ult_iff G.conds.1)).mp (by decide)
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      have h1 : ¬ n - 1 < 3 := h1
      omega
    refine quads H hpl B cont' hn (n / 4) 0 (by omega) (by omega) st1 G.pc hk A G.reach (g1.trans (hv _)) g2 (g3.trans e4) (g4.trans e4) (g5.trans ?_) (g6.trans (hv _)) (g7.trans ?_) (g8.trans ?_)
    · refine (bv_add64 _ _).trans ?_
      rw [e1]
      exact (BitVec.ofNat_add ..).symm.trans (by rw [Nat.sub_add_cancel (by omega)])
    · refine (bv_add64 _ _).trans ?_
      rw [eb, BitVec.add_comm]
      exact congrArg (· + _) (hv 31)
    · refine (bv_add64 _ _).trans ?_
      rw [eb]
      exact congrArg (· + _) (hv 22)
  have zero : ∀ {E : Env} {t : Bool}, (∀ i, E.vars i = ghosts m0 gs i) → (isZ (.var 32)).eval E = t → (t = true ↔ n = 0) := fun {E t} hv h1 ↦ by
    have : E.vars 32 = BitVec.ofNat 64 n := hv 32
    refine (isZ_iff h1).trans ?_
    show E.vars 32 = BitVec.ofNat 64 0 ↔ _
    rw [this]
    exact nat_eq (by omega) (by omega)
  refine go H hpl h (okSum b) gs 0 (by cases b <;> decide) rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) hs ?_
    (allOf_append (fws_in F fun i hi ↦ ?_) ⟨w1, w2, trivial⟩) (by decide) trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ (by cases b <;> decide)
    ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · cases b
    · exact ⟨r1, r2, trivial⟩
    · exact ⟨r1, r2, r3 rfl, trivial⟩
  · have hi : i < 9 := hi
    interval_cases i <;> rfl
  · exact absurd ((isE_iff G.conds.1).mp rfl) hcap
  · exact absurd ((notE_iff (t := true) G.conds.1).mpr rfl) (by decide)
  · have ok := Car.In.of (c := c) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (l := []) (by rw [List.append_nil]; exact G.regs) G.vregs
    obtain ⟨cont', A⟩ := start G ok.1 rfl rfl
    have e : n = 0 := (zero (fun _ ↦ rfl) G.conds.1).mp rfl
    exact cont' st1 G.pc hk (by subst e; exact A) G.reach
  · exact small G hk (fun _ ↦ rfl) fun e ↦ absurd ((zero (fun _ ↦ rfl) G.conds.1).mpr e) (by decide)
  · exact big G hk (fun _ ↦ rfl) fun e ↦ absurd ((zero (fun _ ↦ rfl) G.conds.2.1).mpr e) (by decide)
  · exact small G hk (fun _ ↦ rfl) fun e ↦ absurd ((zero (fun _ ↦ rfl) G.conds.1).mpr e) (by decide)
  · exact big G hk (fun _ ↦ rfl) fun e ↦ absurd ((zero (fun _ ↦ rfl) G.conds.2.1).mpr e) (by decide)

#guard_axioms sum

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
