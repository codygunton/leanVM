module

public import ProverAsm.Whir.Open.Active.Math
public import ProverAsm.Whir.Open.Active.Walks
public import ProverAsm.Whir.Open.Claims.PushKit
import all ProverAsm.Whir.Open.Active.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The two searches for a claim's range (x86-64)

`find_first`: from directive 3039 to 3057, the first block of claim `c` with a factor that is not zero. `find_last`: from 3065 to 3080, the end of the last one. `AtFind`: the state in both.
-/

namespace ProverAsm.Whir.Open.Active

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (go_reg go_word eqN ultN range_ex)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks

@[expose] public section

/-- The blocks' count. -/
def blocks (a : OpenArgs) : Nat := 2 ^ (openLane a - 10)

/-- The terms with the ranges of the first `c` claims. -/
def rangeTerms (a : OpenArgs) (c : Nat) : Model.Whir.StackOpen.Terms := { claimsTerms a with ranges := (List.range c).map (rangeOf (openClaims a).1 (blocks a)) }

/-- Whether claim `c` has a factor on block `h`. -/
def nonzero (a : OpenArgs) (c h : Nat) : Bool := (openClaims a).1.getD (c * blocks a + h) 0 != 0

/-- The words of the ranges' loop. -/
def rangeWords (a : OpenArgs) (pw : BitVec 64 × Nat) : List (Nat × Nat) := (24, blocks a) :: (64, openLane a - 10) :: (128, 24 * blocks a) :: (varWords a ++ (midWords a pw).drop 2)

/-- **Claim `c`'s range is being looked for**: `gamma` is at `gp`. -/
structure AtFind [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (c : Nat) (gp : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (rangeTerms a c) (openClaims a).2.1.toList
    ((5256, gp.toNat) :: (32, (off gp (24 * (c * blocks a) + 16)).toNat) :: (56, (a.rest.length - (c + 1)) * blocks a) :: rangeWords a pw) m
  size : (openClaims a).1.size = a.rest.length * blocks a
  count : c < a.rest.length
  rsi : reg m .rsi = BitVec.ofNat 64 (blocks a)
  rbx : reg m .rbx = off gp (24 * ((c + 1) * blocks a)) - 8#64
  rbp : reg m .rbp = BitVec.ofNat 64 (openLane a - 10)

end

public section

theorem sub_eight (p : BitVec 64) (k : Nat) : off p (k + 8) - 8#64 = off p k := by
  rw [← off_off]
  exact BitVec.add_sub_cancel _ _

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k c : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {gp : BitVec 64}

local notation "Find'" => AtFind rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own c gp

theorem blocks_pos (a : OpenArgs) : 0 < blocks a := Nat.two_pow_pos _

theorem blocks_le (h : a.μ ≤ 30) : blocks a ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by unfold openLane; omega)

/-- **A step that only reads.** -/
theorem AtFind.next (h : Find' m) {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] A g lf m m') (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
    (hw : writesWithin lf.S [] = true) (rsi : reg m' .rsi = BitVec.ofNat 64 (blocks a)) (rbx : reg m' .rbx = off gp (24 * ((c + 1) * blocks a)) - 8#64) (rbp : reg m' .rbp = BitVec.ofNat 64 (openLane a - 10)) : Find' m' :=
  ⟨h.built.leaf hK (fun _ hb ↦ (nomatch hb)) [] hsp hw (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h), h.size, h.count, rsi, rbx, rbp⟩

/-- **The factor of claim `c` on block `h`**, for a template, with the code's tests of its three words. -/
theorem AtFind.elem (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Find' m) {j : Nat} (hj : j < blocks a) :
    Seen S m0 16 m.dmem (off gp (24 * (c * blocks a + j)), 24) ∧ ∀ (env : Env), env.mem0 = m.dmem → env.base 1 = off gp (24 * (c * blocks a + j)) →
      ∃ z0 z1 z2 : Bool, (CmpOp.eq.apply .W64 (env.load 1 0 8) (BitVec.ofNat 64 0) = z0 ∧ CmpOp.eq.apply .W64 (env.load 1 8 8) (BitVec.ofNat 64 0) = z1 ∧ CmpOp.eq.apply .W64 (env.load 1 16 8) (BitVec.ofNat 64 0) = z2) ∧
        nonzero a c j = !(z0 && z1 && z2) := by
  have hlt : c * blocks a + j < (rangeTerms a c).gamma.size := by
    show _ < (openClaims a).1.size
    rw [h.size]
    have := Nat.mul_le_mul_right (blocks a) h.count
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨h1, h2⟩ := h.built.gamma E (h.built.word List.mem_cons_self) hlt
  refine ⟨h1, fun env hm hb ↦ ⟨_, _, _, ⟨limb_test (o := 0) (by rw [hb]; exact BitVec.add_zero _) (hm ▸ h2) 0, limb_test (o := 0) (by rw [hb]; exact BitVec.add_zero _) (hm ▸ h2) 1, limb_test (o := 0) (by rw [hb]; exact BitVec.add_zero _) (hm ▸ h2) 2⟩, ?_⟩⟩
  show ((openClaims a).1.getD _ 0 != 0) = _
  have hz := eq_zero_iff (x := (rangeTerms a c).gamma.getD (c * blocks a + j) 0)
  rw [Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not]
  rw [show (openClaims a).1 = (rangeTerms a c).gamma from rfl, ne_eq, hz]
  tauto

/-- **The first search**, from directive 3039, where the blocks before `d` are zero, to 3057. -/
theorem find_first (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) : ∀ (n d : Nat), blocks a - d = n → d ≤ blocks a → (∀ j < d, nonzero a c j = false) → ∀ st : MachineState, Find' st.data → reg st.data .rdx = BitVec.ofNat 64 d →
    reg st.data .rcx = off gp (24 * (c * blocks a + d) + 16) → st.pc = Host.addrOf (k + 3039) → Reaches s0 st →
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3057) ∧ Find' z.data ∧ ∃ d, First (nonzero a c) (blocks a) d ∧ reg z.data .rax = BitVec.ofNat 64 d ∧ reg z.data .rcx = BitVec.ofNat 64 d) st := fun n ↦ by
  have hbl := blocks_le (a := a) (Blocks.stack_facts E.pre).2.1
  induction n with
  | zero =>
    intro d h1 h2 hz st h rdx rcx hpc hr
    obtain rfl : d = blocks a := by omega
    let g := ghosts m0 openFrame [BitVec.ofNat 64 (blocks a), reg st.data .rcx, 0, off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10)]
    have hrs : atF0.regions g = frameReg m0 openFrame 16 :: [] := rfl
    have ce : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 (blocks a)) = true := by rw [eqW]; exact decide_eq_true rfl
    refine built_go E h.built [] (fun _ hb ↦ (nomatch hb)) wF0 hrs trivial .nil hpc rfl ⟨rdx, rfl, h.rsi, h.rbx, h.rbp, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr
      ⟨fun z hl hz' hK ↦ .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 18) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl), _,
        ⟨Nat.le_refl _, hz, fun h ↦ absurd h (Nat.lt_irrefl _)⟩, go_reg hl .rax (.var 18) (by decide +kernel) rfl, go_reg hl .rcx (.var 18) (by decide +kernel) rfl⟩, fun z hl _ _ ↦ absurd (ce.symm.trans hl.2.1.1) (by decide), trivial⟩
  | succ n ih =>
    intro d h1 h2 hz st h rdx rcx hpc hr
    have hd : d < blocks a := by omega
    obtain ⟨hs, ht⟩ := h.elem E hd
    let g := ghosts m0 openFrame [off gp (24 * (c * blocks a + d)), BitVec.ofNat 64 d, BitVec.ofNat 64 (blocks a), off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10)]
    have hrs : atF.regions g = frameReg m0 openFrame 16 :: [(off gp (24 * (c * blocks a + d)), 24)] := rfl
    obtain ⟨z0, z1, z2, ⟨t0, t1, t2⟩, hnz⟩ := ht (atF.envAt k g st.data) rfl rfl
    have ce : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (blocks a)) (BitVec.ofNat 64 d) = false := by rw [eqN (by omega) (by omega)]; exact decide_eq_false (by omega)
    have found : nonzero a c d = true → First (nonzero a c) (blocks a) d := fun h ↦ ⟨h2, hz, fun _ ↦ h⟩
    have nt : ∀ {p q : Bool}, p = q → (!p) = true → q = false := fun h h' ↦ by subst h; simpa using h'
    refine built_go E h.built [] (fun _ hb ↦ (nomatch hb)) wF hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl
      ⟨rdx, rcx.trans (by rw [← off_off]; rfl), h.rsi, h.rbx, h.rbp, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
      ⟨fun z hl _ _ ↦ absurd (ce.symm.trans hl.2.1.1) (by decide), fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, trivial⟩
    · have e0 := nt t0 hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl), d,
        found (by rw [hnz, e0]; rfl), go_reg hl .rax (.var 19) (by decide +kernel) rfl, go_reg hl .rcx (.var 19) (by decide +kernel) rfl⟩
    · have e1 := nt t1 hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl), d,
        found (by rw [hnz, e1, Bool.and_false]; rfl), go_reg hl .rax (.var 19) (by decide +kernel) rfl, go_reg hl .rcx (.var 19) (by decide +kernel) rfl⟩
    · have e2 : z2 = true := t2.symm.trans hl.2.1.1
      have e1 : (!z1) = false := t1 ▸ hl.2.1.2.1
      have e0 : (!z0) = false := t0 ▸ hl.2.1.2.2.1
      have hzd : nonzero a c d = false := by
        rw [hnz, e2]
        revert e0 e1
        cases z0 <;> cases z1 <;> decide
      refine ih (d + 1) (by omega) hd (fun j hj ↦ ?_) z (h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl))
        (go_reg hl .rdx (.bin .add .W64 (.var 19) (.lit 1)) (by decide +kernel) ?_) (go_reg hl .rcx (.ptr 1 40) (by decide +kernel) ?_) hl.2.2 hz'
      · by_cases hx : j < d
        · exact hz j hx
        · obtain rfl : j = d := by omega
          exact hzd
      · show BinOp.add.apply .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 1) = _
        rw [addW, ← BitVec.ofNat_add]
      · show off (off gp (24 * (c * blocks a + d))) 40 = _
        rw [off_off]
        congr 1
    · have e2 : z2 = false := t2.symm.trans hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl), d,
        found (by rw [hnz, e2, Bool.and_false]; rfl), go_reg hl .rax (.var 19) (by decide +kernel) rfl, go_reg hl .rcx (.var 19) (by decide +kernel) rfl⟩

/-- **The second search**, from directive 3065, where the blocks from `n` on are zero, to 3080. -/
theorem find_last (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {r12 : BitVec 64} : ∀ (n : Nat), n ≤ blocks a → (∀ j, n ≤ j → j < blocks a → nonzero a c j = false) → ∀ st : MachineState, Find' st.data → reg st.data .rcx = BitVec.ofNat 64 n →
    reg st.data .rax = off gp (24 * (c * blocks a + n)) - 8#64 → reg st.data .r12 = r12 → st.pc = Host.addrOf (k + 3065) → Reaches s0 st →
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3080) ∧ Find' z.data ∧ reg z.data .r12 = r12 ∧ ∃ n, Last (nonzero a c) (blocks a) n ∧ reg z.data .r15 = BitVec.ofNat 64 n) st := fun n ↦ by
  have hbl := blocks_le (a := a) (Blocks.stack_facts E.pre).2.1
  induction n with
  | zero =>
    intro h2 hz st h rcx rax hr12 hpc hr
    let g := ghosts m0 openFrame [reg st.data .rax, 0, BitVec.ofNat 64 (blocks a), off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10), r12]
    have hrs : atL0.regions g = frameReg m0 openFrame 16 :: [] := rfl
    exact built_go E h.built [] (fun _ hb ↦ (nomatch hb)) wL0 hrs trivial .nil hpc rfl ⟨rfl, rcx, h.rsi, h.rbx, h.rbp, hr12, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ hr
      ⟨fun z hl hz' hK ↦ .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl),
        go_reg hl .r12 (.var 23) (by decide +kernel) rfl, 0, ⟨Nat.zero_le _, hz, fun h ↦ absurd h (Nat.lt_irrefl _)⟩, go_reg hl .r15 (.lit 0) (by decide +kernel) rfl⟩, trivial⟩
  | succ n ih =>
    intro h2 hz st h rcx rax hr12 hpc hr
    have hd : n < blocks a := h2
    obtain ⟨hs, ht⟩ := h.elem E hd
    let g := ghosts m0 openFrame [off gp (24 * (c * blocks a + n)), BitVec.ofNat 64 (n + 1), BitVec.ofNat 64 (blocks a), off gp (24 * ((c + 1) * blocks a)) - 8#64, BitVec.ofNat 64 (openLane a - 10), r12]
    have hrs : atL.regions g = frameReg m0 openFrame 16 :: [(off gp (24 * (c * blocks a + n)), 24)] := rfl
    obtain ⟨z0, z1, z2, ⟨t0, t1, t2⟩, hnz⟩ := ht (atL.envAt k g st.data) rfl rfl
    have ce : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 1) = false := by rw [ultN (by omega) (by decide)]; exact decide_eq_false (by omega)
    have found : nonzero a c n = true → Last (nonzero a c) (blocks a) (n + 1) := fun h ↦ ⟨h2, hz, fun _ ↦ h⟩
    have nt : ∀ {p q : Bool}, p = q → (!p) = true → q = false := fun h h' ↦ by subst h; simpa using h'
    refine built_go E h.built [] (fun _ hb ↦ (nomatch hb)) wL hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl
      ⟨rax.trans (by rw [show 24 * (c * blocks a + (n + 1)) = 24 * (c * blocks a + n) + 16 + 8 by omega, sub_eight, ← off_off]; rfl), rcx, h.rsi, h.rbx, h.rbp, hr12, trivial⟩ trivial trivial trivial trivial trivial
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (ce.symm.trans hl.2.1.1) (by decide), fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, trivial⟩
    · have e0 := nt t0 hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl),
        go_reg hl .r12 (.var 23) (by decide +kernel) rfl, n + 1, found (by rw [hnz, e0]; rfl), go_reg hl .r15 (.var 19) (by decide +kernel) rfl⟩
    · have e1 := nt t1 hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl),
        go_reg hl .r12 (.var 23) (by decide +kernel) rfl, n + 1, found (by rw [hnz, e1, Bool.and_false]; rfl), go_reg hl .r15 (.var 19) (by decide +kernel) rfl⟩
    · have e2 : z2 = true := t2.symm.trans hl.2.1.1
      have e1 : (!z1) = false := t1 ▸ hl.2.1.2.1
      have e0 : (!z0) = false := t0 ▸ hl.2.1.2.2.1
      have hzd : nonzero a c n = false := by
        rw [hnz, e2]
        revert e0 e1
        cases z0 <;> cases z1 <;> decide
      refine ih (by omega) (fun j hj hj' ↦ ?_) z (h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl))
        (go_reg hl .rcx (.bin .sub .W64 (.var 19) (.lit 1)) (by decide +kernel) ?_) (go_reg hl .rax (.ptr 1 (-8)) (by decide +kernel) ?_) (go_reg hl .r12 (.var 23) (by decide +kernel) rfl) hl.2.2 hz'
      · by_cases hx : n < j
        · exact hz j hx hj'
        · obtain rfl : j = n := by omega
          exact hzd
      · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 1) = _
        rw [sub_lit (by omega)]
        rfl
      · show off gp (24 * (c * blocks a + n)) + BitVec.ofInt 64 (-8) = _
        rw [BitVec.sub_eq_add_neg]
        rfl
    · have e2 : z2 = false := t2.symm.trans hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl) (go_reg hl .rbx (.var 21) (by decide +kernel) rfl) (go_reg hl .rbp (.var 22) (by decide +kernel) rfl),
        go_reg hl .r12 (.var 23) (by decide +kernel) rfl, n + 1, found (by rw [hnz, e2, Bool.and_false]; rfl), go_reg hl .r15 (.var 19) (by decide +kernel) rfl⟩

end

#guard_axioms find_first
#guard_axioms find_last

end ProverAsm.Whir.Open.Active
