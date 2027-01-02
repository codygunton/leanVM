module

public import ProverAsm.Bus.X64.Products.Two.Odd.Body
public import ProverAsm.Bus.X64.Products.Two.Odd.End
public import ProverAsm.Bus.X64.Products.Two.LoopFacts
public import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Step
import ProverAsm.Bus.X64.FoldWindow.RowStep
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Heavy

/-!
# The odd last row of a first message: its arithmetic

`row_chain`: from the row's loads (`body`) over the fifteen walks to the gathered message with the row's summand in it (`last`). `Place` is what the chain finds in place, in terms of the ghosts at its start; `RowAt` that the state is at a
template with the ghosts `ks` still as at the start.
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Closure hiding AccInv accInv_step
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.RowText
open ProverAsm.Bus.X64.Rms (RD RB AccInv accSpec accInv_step incr endArith endArith_ok isRedAcc isRedAcc_eval)
open ProverAsm.Bus.X64.Products.FoldScalarTramp (load_ptr)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What the arithmetic finds in place**: the two factors at their indices, the constants aligned, the limbs of the row `x`, of the low factor `e` and of the high factor `h`, one, and the message `U` gathered so far. -/
structure Place (g0 : Nat → BitVec 64) (d : DataMem) (x : Nat → E) (e h : E) (U : Nat → E) : Prop where
  low : g0 27 + g0 28 * 8#64 = g0 19
  high : g0 29 + (g0 33 + g0 33 * 2#64) * 8#64 = g0 20
  al : (g0 21).toNat % 32 = 0 ∧ (g0 22).toNat % 32 = 0
  row : ∀ j < 12, WordAt d (g0 18 + BitVec.ofNat 64 (8 * j)) 8 (lwk (j % 3) (x (j / 3))).toNat
  lowW : ∀ j < 3, WordAt d (g0 19 + BitVec.ofNat 64 (8 * j)) 8 (lwk j e).toNat
  highW : ∀ j < 3, WordAt d (g0 20 + BitVec.ofNat 64 (8 * j)) 8 (lwk j h).toNat
  one : g0 40 = 1#64
  msg : ∀ j < 12, g0 (41 + j) = lwk (j % 3) (U (j / 3))
  accs : ∀ r, 53 ≤ r → r < 77 → g0 r = 0#64

/-- The regions besides the frame. -/
def rowRs (g0 : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g0 18, 96), (g0 19, 24), (g0 20, 24), (g0 21, 32), (g0 22, 32), (g0 23, 32), (g0 24, 8)]

/-- The places of the frame's vector words. -/
def rowBs : List (Nat × Nat) := [(96, 16), (224, 16), (608, 16), (128, 32), (160, 32), (1088, 32), (1120, 32), (1152, 32), (2208, 32), (2464, 32), (2496, 32), (2528, 32)]

/-- **The state is at the template `A`** of the arithmetic, the ghosts `ks` as at its start. -/
structure RowAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (own : List (BitVec 64 × Nat)) (d0 : DataMem) (k : Nat) (g0 : Nat → BitVec 64) (ks : List Nat) (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  chain : ChainAt rt S σ T pool wp tb cell sc blocks W m0 σ' lines own chainL d0 k (rowRs g0) A g st
  fix : ∀ r ∈ ks, g r = g0 r

end

public section

/-- The checks read no value of the arithmetic. -/
theorem facts_row (x : Nat → E) (e : E) (σ : List (Nat × Sym)) (F F' : List (Nat × Fact RD)) (spec : Nat → Nat → Nat → List (TermD (Lf RD))) : factsOk (arith 1 2 x e) σ F F' spec = factsOk R0 σ F F' spec := rfl

theorem spec_row (x : Nat → E) (e : E) : accSpec (arith 1 2 x e) = accSpec R0 := rfl

theorem facts_end (h : E) (S T U : Nat → E) (σ : List (Nat × Sym)) (F F' : List (Nat × Fact RB)) (spec : Nat → Nat → Nat → List (TermD (Lf RB))) : factsOk (endArith 3 h S T U) σ F F' spec = factsOk RE σ F F' spec := rfl

/-- The accumulators of a template are ghosts from 53 to 76. -/
def accsIn (F : List (Nat × Fact RD)) : Bool :=
  (List.range 4).all fun k ↦ (List.range 3).all fun c ↦ match ghostOf F (.acc k c 0), ghostOf F (.acc k c 1) with
    | some a, some b => decide (53 ≤ a ∧ a < 77 ∧ 53 ≤ b ∧ b < 77)
    | _, _ => false

theorem accs_ok : accsIn Fc4371 = true := by decide +kernel

theorem acc_has : ((List.range 4).all fun k ↦ (List.range 3).all fun c ↦ (List.range 2).all fun w ↦ (ghostOf Facc (.acc k c w)).isSome) = true := by decide +kernel

theorem sums_lt : (sumAt.all fun q ↦ decide (q.2.1 < 4 ∧ q.2.2 < 3)) = true := by decide +kernel

theorem eq_self (v : BitVec 64) : CmpOp.eq.apply .W64 v v = true := by simp [CmpOp.apply]

theorem ult_nat (v w : BitVec 64) : CmpOp.ult.apply .W64 v w = decide (v.toNat < w.toNat) := by simp [CmpOp.apply, low, BitVec.ult]

/-- Accumulators that are zero are the sums zero. -/
theorem accs_zero {F : List (Nat × Fact RD)} (hF : accsIn F = true) {g : Nat → BitVec 64} (h : ∀ r, 53 ≤ r → r < 77 → g r = 0#64) : AccInv F g fun _ ↦ 0 := fun k hk c hc ↦ by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hF k (List.mem_range.mpr hk)) c (List.mem_range.mpr hc)
  split at h1
  · rename_i a b ha hb
    obtain ⟨a1, a2, b1, b2⟩ := of_decide_eq_true h1
    exact ⟨a, b, ha, hb, by rw [h a a1 a2, h b b1 b2, red_zero, lwk_zero]⟩
  · cases h1

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {d0 : DataMem} {k : Nat} {A B : Cut2} {g g0 : Nat → BitVec 64} {s0 st st' : MachineState} {R : MachineState → Prop} {ks : List Nat}
  {x : Nat → E} {e h : E} {U : Nat → E}

local notation "Row'" => RowAt rt S σ T pool wp tb cell sc blocks W m0 σ' lines own d0 k g0
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

omit [Host] in
theorem keep_mem : (∀ r ∈ fixG, 17 ≤ r ∧ r < 53) ∧ ∀ r, 17 ≤ r → r < 53 → r ∈ fixG := by
  constructor
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp hj
    omega
  · exact fun r h1 h2 ↦ List.mem_map.mpr ⟨r - 17, List.mem_range.mpr (by omega), by omega⟩

/-- The factors' places, for a template's aliases. -/
theorem Place.al_ok (Pl : Place g0 d0 x e h U) {m : MachineData} (hrs : B.regions g = frameReg m0 :: rowRs g0) (fx : ∀ r, 17 ≤ r → r < 53 → g r = g0 r) :
    ∀ q ∈ factorAl, q.1.eval (B.envAt k g m) = (B.envAt k g m).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  simp only [factorAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [base_at (i := 1) hrs rfl]
    show BinOp.apply .add .W64 (g 27) (BinOp.apply .mul .W64 (g 28) (BitVec.ofNat 64 8)) = g0 19 + BitVec.ofInt 64 0
    rw [fx 27 (by decide) (by decide), fx 28 (by decide) (by decide), Lin.mul_apply, Lin.add_apply, ← Pl.low]
    exact (BitVec.add_zero _).symm
  · rw [base_at (i := 2) hrs rfl]
    show BinOp.apply .add .W64 (g 29) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 33) (BinOp.apply .mul .W64 (g 33) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g0 20 + BitVec.ofInt 64 0
    rw [fx 29 (by decide) (by decide), fx 33 (by decide) (by decide), Lin.mul_apply, Lin.mul_apply, Lin.add_apply, Lin.add_apply, ← Pl.high]
    exact (BitVec.add_zero _).symm

/-- The constants and the frame's vector words are aligned, for a template's bounds. -/
theorem Place.bd_ok (Pl : Place g0 d0 x e h U) (H : Home') {m : MachineData} (hrs : B.regions g = frameReg m0 :: rowRs g0) :
    ∀ q ∈ [alignFact 4 32, alignFact 5 32] ++ frameBounds rowBs, (q.1.eval (B.envAt k g m)).toNat < q.2 := fun q hq ↦ by
  rcases List.mem_append.mp hq with hq | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (BinOp.apply .and .W64 ((B.envAt k g m).base 4 + BitVec.ofInt 64 0) _).toNat < 1
      rw [base_at (i := 3) hrs rfl]
      exact ProverAsm.Bus.X64.Products.and_mask_lt (n := 5) (by decide) Pl.al.1
    · show (BinOp.apply .and .W64 ((B.envAt k g m).base 5 + BitVec.ofInt 64 0) _).toNat < 1
      rw [base_at (i := 4) hrs rfl]
      exact ProverAsm.Bus.X64.Products.and_mask_lt (n := 5) (by decide) Pl.al.2
  · exact bounds_ok H hrs (by decide +kernel) q hq

/-- **A leaf is at the next template**, with the ghosts `ks'` still as at the start. -/
theorem RowAt.next (H : Home') (Pl : Place g0 d0 x e h U) (r : Row' ks A g st) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hst : lf.stop = .at B.i) {σe : List (Nat × Sym)} {lim : List (Nat × Nat)}
    (hok : chainOk σe A B lf.S lim chainL = true) (hA : A.rs = regs8) (hB : B.rs = regs8 ∧ (B.aliases = factorAl ∨ B.aliases = []) ∧ (B.bounds = [alignFact 4 32, alignFact 5 32] ++ frameBounds rowBs ∨ B.bounds = [])) {ks' : List Nat}
    (hk : keepsOk ks' σe = true) (hs : ∀ r ∈ ks', r ∈ ks) (hg : ∀ r ∈ fixG, r ∈ ks') : Row' ks' B (gOf σe (A.envAt k g st.data)) st' := by
  have fix : ∀ r ∈ ks', gOf σe (A.envAt k g st.data) r = g0 r := fun r1 hr ↦ (gOf_none (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hk r1 hr))).trans (r.fix r1 (hs r1 hr))
  have fx : ∀ r1, 17 ≤ r1 → r1 < 53 → gOf σe (A.envAt k g st.data) r1 = g0 r1 := fun r1 h1 h2 ↦ fix r1 (hg r1 (keep_mem.2 r1 h1 h2))
  obtain ⟨hr, hal, hbd⟩ := hB
  have hrs : B.regions (gOf σe (A.envAt k g st.data)) = frameReg m0 :: rowRs g0 := by
    rw [← r.chain.regions]
    show B.rs.map _ = A.rs.map _
    rw [hr, hA]
    refine List.map_congr_left fun q hq ↦ ?_
    have hq' : 17 ≤ q.1 ∧ q.1 < 53 := by
      simp only [regs8, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [fx _ hq'.1 hq'.2, r.fix _ (hs _ (hg _ (keep_mem.2 _ hq'.1 hq'.2)))]
  refine ⟨r.chain.next H hl hst hok (fun q hq ↦ ?_) (fun q hq ↦ ?_), fix⟩
  · rcases hal with hal | hal <;> rw [hal] at hq
    · exact Pl.al_ok hrs fx q hq
    · cases hq
  · rcases hbd with hbd | hbd <;> rw [hbd] at hq
    · exact Pl.bd_ok H hrs q hq
    · cases hq

/-- A word of a region that the chain reads, as a load. -/
theorem RowAt.load (r : Row' ks A g st) {i : Nat} {b v : BitVec 64} {n o : Nat} (hi : (rowRs g0)[i]? = some (b, n)) (ho : o + 8 ≤ n) (hw : WordAt d0 (b + BitVec.ofNat 64 o) 8 v.toNat) : (A.envAt k g st.data).load (i + 1) o 8 = v := by
  refine load_ptr (x := b + BitVec.ofNat 64 o) (by rw [base_at r.chain.regions hi]) (hw.of_agree fun j hj ↦ r.chain.same _ ?_)
  refine (r.chain.seen _ (List.mem_of_getElem? hi)).stack _ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by show o + j < n; omega)

/-- The loads of the row and of the low factor. -/
theorem RowAt.loads (r : Row' ks A g st) (Pl : Place g0 d0 x e h U) : ∀ a o q, (arith 1 2 x e).load a o = some q → (A.envAt k g st.data).load a o 8 = lwk q.2.1 ((arith 1 2 x e).val q.1 q.2.2) := by
  intro a o q hq
  simp only [arith] at hq
  split at hq
  · rename_i hc
    obtain ⟨rfl, hlt, hm⟩ := hc
    cases hq
    have h1 := Pl.row (o / 8) (by omega)
    rw [show 8 * (o / 8) = o by omega, show o / 8 % 3 = o % 24 / 8 by omega, show o / 8 / 3 = o / 24 by omega] at h1
    refine (r.load (i := 0) rfl (by show o + 8 ≤ 96; omega) h1).trans ?_
    show _ = lwk (o % 24 / 8) (if o / 24 < 4 then x (o / 24) else 1)
    rw [ite_eq_left (by omega)]
  · split at hq
    · rename_i hc
      obtain ⟨rfl, hlt, hm⟩ := hc
      cases hq
      have h1 := Pl.lowW (o / 8) (by omega)
      rw [show 8 * (o / 8) = o by omega] at h1
      exact r.load (i := 1) rfl (by show o + 8 ≤ 24; omega) h1
    · cases hq

/-- The loads of the high factor. -/
theorem RowAt.loadsE (r : Row' ks A g st) (Pl : Place g0 d0 x e h U) (Sm Tm : Nat → E) : ∀ a o q, (endArith 3 h Sm Tm U).load a o = some q → (A.envAt k g st.data).load a o 8 = lwk q.2.1 ((endArith 3 h Sm Tm U).val q.1 q.2.2) := by
  intro a o q hq
  simp only [endArith] at hq
  split at hq
  · rename_i hc
    obtain ⟨rfl, hlt, hm⟩ := hc
    cases hq
    have h1 := Pl.highW (o / 8) (by omega)
    rw [show 8 * (o / 8) = o by omega] at h1
    exact r.load (i := 2) rfl (by show o + 8 ≤ 24; omega) h1
  · cases hq

/-- **The facts across an edge** of the row's arithmetic. -/
theorem RowAt.facts (r : Row' ks A g st) (Pl : Place g0 d0 x e h U) {σe : List (Nat × Sym)} {F F' : List (Nat × Fact RD)} (hf : factsOk R0 σe F F' (fun _ _ _ ↦ []) = true) (hF : FactsHold (arith 1 2 x e) F g) :
    FactsHold (arith 1 2 x e) F' (gOf σe (A.envAt k g st.data)) :=
  factsOk_inv (arith_ok 1 2 x e) ((facts_row x e σe F F' _).trans hf) hF (r.loads Pl)

/-- **The facts across an edge** of the product with the high factor. -/
theorem RowAt.factsE (r : Row' ks A g st) (Pl : Place g0 d0 x e h U) {Sm Tm : Nat → E} {σe : List (Nat × Sym)} {F F' : List (Nat × Fact RB)} (hf : factsOk RE σe F F' (fun _ _ _ ↦ []) = true) (hF : FactsHold (endArith 3 h Sm Tm U) F g) :
    FactsHold (endArith 3 h Sm Tm U) F' (gOf σe (A.envAt k g st.data)) :=
  factsOk_inv (endArith_ok 3 h Sm Tm U) ((facts_end h Sm Tm U σe F F' _).trans hf) hF (r.loadsE Pl Sm Tm)

set_option maxHeartbeats 1000000 in
/-- **The row's arithmetic up to the accumulators**: they are the summand's. -/
theorem row_sums (H : Home') (hp : Placed productsCode k) (Pl : Place g0 d0 x e h U) (h34 : g0 36 = g0 30 + 1#64) (r : Row' fixA body g0 st) (hs : Reaches s0 st)
    (cont : ∀ st' g', Row' fixG summed g' st' → AccInv Facc g' (fun n ↦ 0 + incr (arith 1 2 x e) n) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have F0 : FactsHold (arith 1 2 x e) Fbody g0 := fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · show g0 40 = xsD _ (lims (arith 1 2 x e) [.v 4] 0 0)
      rw [xsD_lims, Pl.one]
      show _ = lwk 0 (([.v 4] : List RD).map fun a ↦ val x e a).sum
      rw [List.map_singleton, List.sum_singleton]
      exact (ProverAsm.Bus.X64.FoldWindow.lwk_one 0).symm
    · obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
      trivial
  have sA : ∀ r ∈ fixA, r ∈ fixA := fun _ h ↦ h
  have sG : ∀ r ∈ fixG, r ∈ fixA := fun r hr ↦ List.mem_map.mpr ⟨r - 17, List.mem_range.mpr (by have := keep_mem.1 r hr; omega), by have := keep_mem.1 r hr; omega⟩
  refine r.chain.step H hp w1 ⟨trivial, trivial⟩ hs ⟨fun st1 l1 s1 ↦ ?_, trivial⟩
  have r1 := r.next H Pl l1 rfl w1_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w1_keep sA sG
  have F1 := r.facts Pl w1_facts F0
  refine r1.chain.step H hp w2 ⟨trivial, trivial⟩ s1 ⟨fun st2 l2 s2 ↦ ?_, trivial⟩
  have r2 := r1.next H Pl l2 rfl w2_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w2_keep sA sG
  have F2 := r1.facts Pl w2_facts F1
  refine r2.chain.step H hp w3 ⟨trivial, trivial⟩ s2 ⟨fun st3 l3 s3 ↦ ?_, trivial⟩
  have r3 := r2.next H Pl l3 rfl w3_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w3_keep sA sG
  have F3 := r2.facts Pl w3_facts F2
  refine r3.chain.step H hp w4 ⟨trivial, trivial⟩ s3 ⟨fun st4 l4 s4 ↦ ?_, trivial⟩
  have r4 := r3.next H Pl l4 rfl w4_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w4_keep sA sG
  have F4 := r3.facts Pl w4_facts F3
  refine r4.chain.step H hp w5 ⟨trivial, trivial⟩ s4 ⟨fun st5 l5 s5 ↦ ?_, trivial⟩
  have r5 := r4.next H Pl l5 rfl w5_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w5_keep sA sG
  have F5 := r4.facts Pl w5_facts F4
  refine r5.chain.step H hp w6 ⟨trivial, trivial⟩ s5 ⟨fun st6 l6 s6 ↦ ?_, trivial⟩
  have r6 := r5.next H Pl l6 rfl w6_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w6_keep sA sG
  have F6 := r5.facts Pl w6_facts F5
  refine r6.chain.step H hp w7 ⟨trivial, trivial⟩ s6 ⟨fun st7 l7 s7 ↦ ?_, trivial⟩
  have r7 := r6.next H Pl l7 rfl w7_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w7_keep sA sG
  have F7 := r6.facts Pl w7_facts F6
  refine r7.chain.step H hp w8 ⟨trivial, trivial⟩ s7 ⟨fun st8 l8 s8 ↦ ?_, trivial⟩
  have r8 := r7.next H Pl l8 rfl w8_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w8_keep sA sG
  have F8 := r7.facts Pl w8_facts F7
  refine r8.chain.step H hp w9 ⟨trivial, trivial, trivial⟩ s8 ⟨fun st9 l9 _ ↦ ?_, fun st9 l9 s9 ↦ ?_, trivial⟩
  · exfalso
    have hc : (!CmpOp.eq.apply .W64 (gOf _ _ 36) (BinOp.apply .add .W64 (gOf _ _ 30) (BitVec.ofNat 64 1))) = true := l9.2.1.1
    rw [r8.fix 36 (sG 36 (keep_mem.2 36 (by decide) (by decide))), r8.fix 30 (sG 30 (keep_mem.2 30 (by decide) (by decide))), Lin.add_apply, h34, eq_self] at hc
    cases hc
  · have r9 := r8.next H Pl l9 rfl w9_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ w9_keep sG fun _ h ↦ h
    have z8 := accs_zero accs_ok fun r1 h1 h2 ↦ (r8.fix r1 (List.mem_map.mpr ⟨r1 - 17, List.mem_range.mpr (by omega), by omega⟩)).trans (Pl.accs r1 h1 h2)
    exact cont st9 _ r9 (accInv_step (arith_ok 1 2 x e) ((facts_row x e _ _ _ _).trans w9_facts) F8 (r8.loads Pl) z8 (fun q hq _ _ _ _ ↦ List.all_eq_true.mp acc_new q hq)
      fun a ha c hc w hw ↦ List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp acc_has a (List.mem_range.mpr ha)) c (List.mem_range.mpr hc)) w (List.mem_range.mpr hw)) s9

set_option maxHeartbeats 1000000 in
/-- **The product with the high factor, and the row in the gathered message.** -/
theorem row_end (H : Home') (hp : Placed productsCode k) (Pl : Place g0 d0 x e h U) (h33 : (g0 33).toNat < (g0 34).toNat) (h38 : (g0 36).toNat ≤ (g0 38).toNat) {Sm : Nat → E} (r : Row' fixG summed g st) (I : AccInv Facc g Sm) (hs : Reaches s0 st)
    (cont : ∀ st' g', Row' fixG last g' st' → (∀ j < 12, g' (100 + j) = lwk (j % 3) (U (j / 3) + h * Sm (j / 3))) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have sG : ∀ r ∈ fixG, r ∈ fixG := fun _ h ↦ h
  have fx : ∀ {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}, Row' fixG A g st → ∀ r1, 17 ≤ r1 → r1 < 53 → g r1 = g0 r1 := fun r r1 h1 h2 ↦ r.fix r1 (keep_mem.2 r1 h1 h2)
  refine r.chain.step H hp e1 ⟨rfl, trivial, trivial⟩ hs ⟨fun st1 l1 _ ↦ ?_, fun st1 l1 s1 ↦ ?_, trivial⟩
  · exfalso
    have hc : (!CmpOp.ult.apply .W64 (g 33) (g 34)) = true := l1.2.1.1
    rw [fx r 33 (by decide) (by decide), fx r 34 (by decide) (by decide)] at hc
    rw [ult_nat, decide_eq_true h33] at hc
    cases hc
  have r1 := r.next H Pl l1 rfl e1_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ e1_keep sG sG
  have F1 : FactsHold (endArith 3 h Sm (fun _ ↦ 0) U) Fc4703 (gOf (σAt e1.S1 c4703 100) (summed.envAt k g st.data)) := fun q hq ↦ by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj := List.mem_range.mp hj
      show gOf _ _ (41 + j) = xsD _ (lims (endArith 3 h Sm (fun _ ↦ 0) U) [.u (j / 3)] (j % 3) 0)
      rw [xsD_lims, fx r1 _ (by omega) (by omega), Pl.msg j hj]
      show _ = lwk _ (([.u (j / 3)] : List RB).map fun a ↦ ProverAsm.Bus.X64.Rms.endVal h Sm (fun _ ↦ 0) U a).sum
      rw [List.map_singleton, List.sum_singleton]
      rfl
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      have h1 := List.all_eq_true.mp e1_sums q' hq'
      have hlt := of_decide_eq_true (List.all_eq_true.mp sums_lt q' hq')
      show gOf _ _ q'.1 = xsD _ (lims (endArith 3 h Sm (fun _ ↦ 0) U) [.s q'.2.1] q'.2.2 0)
      rw [xsD_lims]
      show _ = lwk _ (([.s q'.2.1] : List RB).map fun a ↦ ProverAsm.Bus.X64.Rms.endVal h Sm (fun _ ↦ 0) U a).sum
      rw [List.map_singleton, List.sum_singleton]
      split at h1
      · rename_i Tr hT
        rw [gOf_some hT]
        obtain ⟨lo, hi, elo, ehi, hv⟩ := isRedAcc_eval (env := summed.envAt k g st.data) h1
        obtain ⟨j0, j1, e0, e1, hr⟩ := I q'.2.1 hlt.1 q'.2.2 hlt.2
        rw [elo] at e0; rw [ehi] at e1
        cases e0; cases e1
        exact hv.trans hr
      · cases h1
  refine r1.chain.step H hp e2 ⟨trivial, trivial⟩ s1 ⟨fun st2 l2 s2 ↦ ?_, trivial⟩
  have r2 := r1.next H Pl l2 rfl e2_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ e2_keep sG sG
  have F2 := r1.factsE Pl e2_facts F1
  refine r2.chain.step H hp e3 ⟨trivial, trivial⟩ s2 ⟨fun st3 l3 s3 ↦ ?_, trivial⟩
  have r3 := r2.next H Pl l3 rfl e3_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ e3_keep sG sG
  have F3 := r2.factsE Pl e3_facts F2
  refine r3.chain.step H hp e4 ⟨trivial, trivial⟩ s3 ⟨fun st4 l4 s4 ↦ ?_, trivial⟩
  have r4 := r3.next H Pl l4 rfl e4_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ e4_keep sG sG
  have F4 := r3.factsE Pl e4_facts F3
  refine r4.chain.step H hp e5 ⟨trivial, trivial⟩ s4 ⟨fun st5 l5 s5 ↦ ?_, trivial⟩
  have r5 := r4.next H Pl l5 rfl e5_ok rfl ⟨rfl, .inl rfl, .inl rfl⟩ e5_keep sG sG
  have F5 := r4.factsE Pl e5_facts F4
  refine r5.chain.step H hp e6 ⟨trivial, trivial, trivial⟩ s5 ⟨fun st6 l6 _ ↦ ?_, fun st6 l6 s6 ↦ ?_, trivial⟩
  · exfalso
    have hc : CmpOp.ult.apply .W64 (gOf _ _ 38) (gOf _ _ 36) = true := l6.2.1.1
    rw [fx r5 36 (by decide) (by decide), fx r5 38 (by decide) (by decide), ult_nat] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  · have r6 := r5.next H Pl l6 rfl e6_ok rfl ⟨rfl, .inr rfl, .inr rfl⟩ e6_keep sG sG
    have F6 := r5.factsE Pl e6_facts F5
    refine cont st6 _ r6 (fun j hj ↦ ?_) s6
    have h1 : _ = xsD _ (lims (endArith 3 h Sm (fun _ ↦ 0) U) [.u (j / 3), .p (j / 3)] (j % 3) 0) := F6 (100 + j, .lim [.u (j / 3), .p (j / 3)] (j % 3) 0) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    rw [h1, xsD_lims]
    show lwk _ (([.u (j / 3), .p (j / 3)] : List RB).map fun a ↦ ProverAsm.Bus.X64.Rms.endVal h Sm (fun _ ↦ 0) U a).sum = _
    rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton]
    rfl

end

end

end ProverAsm.Bus.X64.Products.Two.Odd

#guard_axioms ProverAsm.Bus.X64.Products.Two.Odd.row_sums
#guard_axioms ProverAsm.Bus.X64.Products.Two.Odd.row_end
