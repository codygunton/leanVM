module

public import ProverAsm.Whir.Open.Active.PatModel
public import ProverAsm.Whir.Open.Active.Ranges
public import ProverAsm.Whir.Open.Claims.Calls
public import ProverAsm.Whir.Open.Claims.Factors
public import ProverAsm.Whir.Open.Claims.Search
import all ProverAsm.Whir.Open.Active.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The bytes of a pattern's active blocks (x86-64)

`marks_all`: from directive 3134 with no byte of the new block written to 3165 with all of them: byte `h` says whether one of the pattern's claims has a factor on block `h`.

- `AtPat`: the state at directive 3110. `AtMark`: the state in the loop over the blocks.
- `scan`: one block, from 3144 to 3128. `mark_step`: to 3134 or 3165.
-/

namespace ProverAsm.Whir.Open.Active

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' go_byte eqN ultN range_ex own_apart merge_byte word_of)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks patList

@[expose] public section

/-- The words of the patterns' loop: `gamma` is at `gp`, the patterns are at `pp`. -/
def patWords (a : OpenArgs) (pw : BitVec 64 × Nat) (gp pp : BitVec 64) : List (Nat × Nat) :=
  (24, blocks a) :: (32, gp.toNat) :: (56, (off pp (120 * patCount a)).toNat) :: (5256, gp.toNat) :: (5304, pp.toNat) :: (64, openLane a - 10) :: (varWords a ++ (midWords a pw).drop 2)

/-- **Directive 3110**: patterns `j` on have no active blocks yet. -/
structure AtPat [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (x : List (BitVec 64 × Nat)) (j : Nat) (gp pp : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x (patTerms a j) (openClaims a).2.1.toList (patWords a pw gp pp) m
  size : (openClaims a).1.size = a.rest.length * blocks a
  count : j < patCount a
  r12 : reg m .r12 = off pp (120 * j)
  rbp : reg m .rbp = BitVec.ofNat 64 (openLane a - 10)
  r14 : reg m .r14 = BitVec.ofNat 64 (a.rest.length * blocks a)
  r15 : reg m .r15 = a.stackVec

/-- **Pattern `j`'s blocks are being marked** in the new block `q`: the first `h` are. -/
structure AtMark [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (j : Nat) (gp pp q : BitVec 64) (h : Nat) (m : MachineData) : Prop where
  pat : AtPat rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(q, blocks a)] j gp pp m
  marks : ∀ i < h, BoolAt m.dmem (off q i) (anyOn a (claimsOf a j) i)
  rbx : reg m .rbx = q
  rdi : reg m .rdi = BitVec.ofNat 64 h
  r10 : reg m .r10 = gp
  r11 : reg m .r11 = off pp (120 * j + 120)

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k j h t : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {gp pp q cp : BitVec 64}

local notation "Pat'" => AtPat rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own
local notation "Mark'" => AtMark rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own j gp pp q

/-- **The patterns' `Vec`** and pattern `j`. -/
theorem AtPat.pats (H : Pat' x j gp pp m) : VecOfAt m.dmem (ofr m0 5296) pp 120 8 (PatternAt m.dmem) (patTerms a j).patterns := by
  obtain ⟨-, -, ⟨p, hp⟩, -⟩ := H.built.terms
  rw [ofr_off] at hp
  have h1 := wordAt_of_usizeAt hp.2.1
  rw [ofr_off] at h1
  have h2 : OfrWord m0 5304 pp.toNat m := H.built.word (List.mem_of_getElem? (i := 4) rfl)
  have e : p = pp := BitVec.eq_of_toNat_eq (h1.2.symm.trans h2.2)
  exact e ▸ hp

theorem AtPat.lt (H : Pat' x j gp pp m) : j < (patTerms a j).patterns.length := (patList_length a j).symm ▸ H.count

/-- **The claims of pattern `j`**, in a held block that is not `gamma`'s. -/
theorem AtPat.claims (H : Pat' x j gp pp m) : ∃ cp, VecOfAt m.dmem (off (off pp (120 * j)) 24) cp 8 8 (UsizeAt m.dmem) (claimsOf a j) ∧
    ∀ b ∈ vecBlock m.dmem (off (off pp (120 * j)) 24) 8, b ∈ own ∧ b ∉ x ∧ b ∉ vecBlock m.dmem (ofr m0 5248) 24 := by
  have hv := H.pats
  obtain ⟨-, ⟨cp, hc⟩, -⟩ := hv.2.2.2.2.2.2 j H.lt
  refine ⟨cp, (patList_claims H.lt) ▸ hc, fun b hb ↦ ?_⟩
  have h1 : b ∈ patternsBlocks m.dmem (ofr m0 5296) (patTerms a j).patterns.length := Claims.pat_block hv H.lt (by
    unfold patternBlocks
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr hb))))
  refine ⟨(H.built.pats b h1).1, (H.built.pats b h1).2, fun hg ↦ ?_⟩
  have hn := ((((gamma_perm m.dmem (ofr m0 5248) _ (patTerms a j).rings.length).append_right (vecBlock m.dmem (ofr m0 11864) 24)).append_left x).nodup_iff.mp H.built.busy_nodup)
  have h2 := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1).2.2 b hg b
  refine h2 ?_ rfl
  unfold gammaRest
  rw [show off (ofr m0 5248) 48 = ofr m0 5296 from ofr_off m0 5248 48]
  exact List.mem_append_right _ (List.mem_append_left _ h1)

/-- **The factor of claim `c` on block `h`**, in `gamma`'s block, with the code's tests of its three words. -/
theorem AtPat.elem (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (H : Pat' x j gp pp m) {c : Nat} (hc : c < a.rest.length) (hh : h < blocks a) :
    (∃ b ∈ vecBlock m.dmem (ofr m0 5248) 24, b.1 = gp ∧ 24 * (c * blocks a + h) + 24 ≤ b.2 ∧ b ∈ own) ∧ Seen S m0 16 m.dmem (off gp (24 * (c * blocks a + h)), 24) ∧ ∀ (env : Env), env.mem0 = m.dmem → env.base 2 = off gp (24 * (c * blocks a + h)) →
      ∃ z0 z1 z2 : Bool, (CmpOp.eq.apply .W64 (env.load 2 0 8) (BitVec.ofNat 64 0) = z0 ∧ CmpOp.eq.apply .W64 (env.load 2 8 8) (BitVec.ofNat 64 0) = z1 ∧ CmpOp.eq.apply .W64 (env.load 2 16 8) (BitVec.ofNat 64 0) = z2) ∧
        nonzero a c h = !(z0 && z1 && z2) := by
  have hlt : c * blocks a + h < (patTerms a j).gamma.size := by
    show _ < (openClaims a).1.size
    rw [H.size]
    have := Nat.mul_le_mul_right (blocks a) hc
    rw [Nat.succ_mul] at this
    omega
  have hw : OfrWord m0 5256 gp.toNat m := H.built.word (List.mem_of_getElem? (i := 3) rfl)
  obtain ⟨h1, h2⟩ := H.built.gamma E hw hlt
  refine ⟨?_, h1, fun env hm hb ↦ ⟨_, _, _, ⟨limb_test (o := 0) (by rw [hb]; exact BitVec.add_zero _) (hm ▸ h2) 0, limb_test (o := 0) (by rw [hb]; exact BitVec.add_zero _) (hm ▸ h2) 1, limb_test (o := 0) (by rw [hb]; exact BitVec.add_zero _) (hm ▸ h2) 2⟩, ?_⟩⟩
  · obtain ⟨p, hp⟩ := H.built.terms.1
    have h3 := hp.words.1
    rw [ofr_off] at h3
    have ep : p = gp := BitVec.eq_of_toNat_eq (h3.symm.trans hw.2)
    subst ep
    have ho : ∀ b ∈ vecBlock m.dmem (ofr m0 5248) 24, b ∈ own := fun b hb ↦ (H.built.held (List.mem_append_left _ (mem_termsBlocks.mpr (.inl hb)))).1
    obtain ⟨b, hb, e1, e2, -⟩ := elem_seen E H.built.mid.kept hp ho (by rw [Array.length_toList]; exact hlt) (by decide)
    exact ⟨b, hb, e1, e2, ho b hb⟩
  show ((openClaims a).1.getD _ 0 != 0) = _
  have hz := eq_zero_iff (x := (patTerms a j).gamma.getD (c * blocks a + h) 0)
  rw [Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not]
  rw [show (openClaims a).1 = (patTerms a j).gamma from rfl, ne_eq, hz]
  tauto

/-- The sizes of the loops. -/
theorem sizes (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) :
    openLane a - 10 < 64 ∧ 0 < blocks a ∧ blocks a ≤ 2 ^ 20 ∧ a.rest.length ≤ 511 ∧ a.rest.length * blocks a ≤ 511 * 2 ^ 20 ∧ patCount a ≤ 511 := by
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hm : maxStackedClaims = 512 := rfl
  have hc := (Claims.after_sizes (a := a) b1 (Nat.le_refl _)).count
  rw [Claims.claimsAfter_all] at hc
  have hl : openLane a = a.μ - 6 := rfl
  have hbl := blocks_le (a := a) b2
  exact ⟨by omega, blocks_pos a, hbl, by omega, Nat.mul_le_mul (by omega) hbl, by unfold patCount; omega⟩

/-- **A step that only reads.** -/
theorem AtMark.next (H : Mark' h m) {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] A g lf m m') (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
    (hw : writesWithin lf.S [] = true) (r : reg m' .r12 = off pp (120 * j) ∧ reg m' .rbp = BitVec.ofNat 64 (openLane a - 10) ∧ reg m' .r14 = BitVec.ofNat 64 (a.rest.length * blocks a) ∧ reg m' .r15 = a.stackVec ∧ reg m' .rbx = q ∧
      reg m' .rdi = BitVec.ofNat 64 h ∧ reg m' .r10 = gp ∧ reg m' .r11 = off pp (120 * j + 120)) (hh : h ≤ blocks a) : Mark' h m' := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := r
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] hsp (Nat.add_comm _ _) hw (fun _ h ↦ (nomatch h))
  have hq : (q, blocks a) ∈ own := H.pat.built.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  refine ⟨⟨H.pat.built.leaf hK (fun _ hb ↦ (nomatch hb)) [] hsp hw (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h), H.pat.size, H.pat.count, r1, r2, r3, r4⟩, fun i hi ↦ ?_, r5, r6, r7, r8⟩
  exact boolAt_keep (Claims.same_bytes (L := []) ⟨k2.frame, k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩, k2.state⟩ hq (o := i) (n := 1) (by simp only; omega)) (H.marks i hi)

/-- **One block**, from directive 3144, where the first `t` claims have no factor on it, to 3128 with the block's byte in AL. -/
theorem scan (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hh : h < blocks a) : ∀ (n t : Nat), (claimsOf a j).length - t = n → t ≤ (claimsOf a j).length → (∀ i (hi : i < (claimsOf a j).length), i < t → nonzero a (claimsOf a j)[i] h = false) →
    ∀ st : MachineState, Mark' h st.data → VecOfAt st.data.dmem (off (off pp (120 * j)) 24) cp 8 8 (UsizeAt st.data.dmem) (claimsOf a j) → reg st.data .rcx = cp → reg st.data .rsi = BitVec.ofNat 64 (8 * (claimsOf a j).length) →
    reg st.data .r9 = BitVec.ofNat 64 (8 * t) → reg st.data .r8 = off gp (24 * h) → st.pc = Host.addrOf (k + 3144) → Reaches s0 st →
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3128) ∧ Mark' h z.data ∧ Sym.byteOf (UnOp.trunc.apply .W8 (reg z.data .rax)) 0 = if anyOn a (claimsOf a j) h then 1 else 0) st := fun n ↦ by
  obtain ⟨hb63, hbp, hbl, hr, hrb, -⟩ := sizes E hn
  induction n with
  | zero =>
    intro t h1 h2 hz st H hv rcx rsi r9 r8 hpc hs
    obtain rfl : t = (claimsOf a j).length := by omega
    let g := ghosts m0 openFrame [0, 0, BitVec.ofNat 64 (8 * (claimsOf a j).length), 0, cp, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), off gp (24 * h), q, BitVec.ofNat 64 h, off pp (120 * j), off pp (120 * j + 120), gp, a.stackVec]
    have hrs : atC0.regions g = frameReg m0 openFrame 16 :: [] := rfl
    have ce : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (8 * (claimsOf a j).length)) (BitVec.ofNat 64 (8 * (claimsOf a j).length)) = true := by rw [eqW]; exact decide_eq_true rfl
    refine built_go E H.pat.built [] (fun _ hb ↦ (nomatch hb)) wC0 hrs trivial .nil hpc rfl ⟨rsi, r9, rcx, H.pat.rbp, H.pat.r14, r8, H.rbx, H.rdi, H.pat.r12, H.r11, H.r10, H.pat.r15, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ hs
      ⟨fun z hl hz' hK ↦ .done _ ⟨hz', hl.2.2, H.next hK (by decide +kernel) (by decide +kernel) ⟨go_reg hl .r12 (.var 28) (by decide +kernel) rfl, go_reg hl .rbp (.var 23) (by decide +kernel) rfl, go_reg hl .r14 (.var 24) (by decide +kernel) rfl, go_reg hl .r15 (.var 31) (by decide +kernel) rfl,
        go_reg hl .rbx (.var 26) (by decide +kernel) rfl, go_reg hl .rdi (.var 27) (by decide +kernel) rfl, go_reg hl .r10 (.var 30) (by decide +kernel) rfl, go_reg hl .r11 (.var 29) (by decide +kernel) rfl⟩ (Nat.le_of_lt hh), ?_⟩, fun z hl _ _ ↦ absurd (ce.symm.trans hl.2.1.1) (by decide), trivial⟩
    have ha : anyOn a (claimsOf a j) h = false := by
      unfold anyOn
      rw [List.any_eq_false]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      rw [hz i hi hi]
      decide
    rw [go_reg hl .rax (.lit 0) (by decide +kernel) (x := BitVec.ofNat 64 0) rfl, ha]
    decide
  | succ n ih =>
    intro t h1 h2 hz st H hv rcx rsi r9 r8 hpc hs
    have ht : t < (claimsOf a j).length := by omega
    have hcm := List.getElem_mem ht
    have hc := claimsOf_lt hcm
    have hct := hv.2.2.2.2.2.2 t ht
    have hlen : (claimsOf a j).length < 2 ^ 61 := by
      have hN := hv.2.2.2.2.2.1
      unfold NoWrap at hN
      have : cp.toNat ≠ 0 := fun h ↦ hv.2.2.2.1 (BitVec.eq_of_toNat_eq h)
      omega
    generalize hce : (claimsOf a j)[t] = c at hcm hc hct
    obtain ⟨⟨b, hb, hbg, hb2, hbo⟩, hs2, hzt⟩ := H.pat.elem (h := h) E hc hh
    obtain ⟨cp', hcp, hcb⟩ := H.pat.claims
    have hcc : cp' = cp := BitVec.eq_of_toNat_eq ((wordAt_of_usizeAt hcp.2.1).2.symm.trans (wordAt_of_usizeAt hv.2.1).2)
    obtain ⟨b', hb', hbc, hb2', hs1⟩ := elem_seen E H.pat.built.mid.kept hv (fun b hb ↦ (hcb b hb).1) ht (by decide)
    have hap : Apart (off cp (8 * t)) 8 (off gp (24 * (c * blocks a + h))) 24 := hbc ▸ hbg ▸ own_apart H.pat.built.mid.kept (hcb b' hb').1 hbo (fun e ↦ (hcb b' hb').2.2 (e ▸ hb)) hb2' hb2 (by decide) (by decide)
    have hcN : c * blocks a + blocks a ≤ a.rest.length * blocks a := by
      have := Nat.mul_le_mul_right (blocks a) hc
      rwa [Nat.succ_mul] at this
    let g := ghosts m0 openFrame [off cp (8 * t), off gp (24 * (c * blocks a + h)), BitVec.ofNat 64 (8 * (claimsOf a j).length), BitVec.ofNat 64 (8 * t), cp, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), off gp (24 * h), q, BitVec.ofNat 64 h,
      off pp (120 * j), off pp (120 * j + 120), gp, a.stackVec, BitVec.ofNat 64 (blocks a), BitVec.ofNat 64 c]
    have hrs : atC.regions g = frameReg m0 openFrame 16 :: [(off cp (8 * t), 8), (off gp (24 * (c * blocks a + h)), 24)] := rfl
    obtain ⟨z0, z1, z2, ⟨t0, t1, t2⟩, hnz⟩ := hzt (atC.envAt k g st.data) rfl rfl
    have ce : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (8 * (claimsOf a j).length)) (BitVec.ofNat 64 (8 * t)) = false := by rw [eqN (by omega) (by omega)]; exact decide_eq_false (by omega)
    have eix : BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (openLane a - 10)) = BitVec.ofNat 64 (c * blocks a) := shl_lit c hb63
    have c1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (a.rest.length * blocks a)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (openLane a - 10))) = false := by
      rw [eix, ultN (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have c2 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (blocks a)) (BinOp.sub.apply .W64 (BitVec.ofNat 64 (a.rest.length * blocks a)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (openLane a - 10)))) = true ∨
        CmpOp.eq.apply .W64 (BitVec.ofNat 64 (blocks a)) (BinOp.sub.apply .W64 (BitVec.ofNat 64 (a.rest.length * blocks a)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (openLane a - 10)))) = true := by
      rw [eix, sub_lit (by omega), ultN (by omega) (by omega), eqN (by omega) (by omega)]
      simp only [decide_eq_true_eq]
      omega
    have nt : ∀ {p q : Bool}, p = q → (!p) = true → q = false := fun h h' ↦ by subst h; simpa using h'
    have found : nonzero a c h = true → anyOn a (claimsOf a j) h = true := fun h ↦ List.any_eq_true.mpr ⟨c, hcm, h⟩
    have go : ∀ (z : MachineState) (lf : Leaf), lf.Holds (atC.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] atC g lf st.data z.data → (lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) ∧ writesWithin lf.S [] = true) →
        (lf.S.reg .r12 = some (.var 28) ∧ lf.S.reg .rbp = some (.var 23) ∧ lf.S.reg .r14 = some (.var 24) ∧ lf.S.reg .r15 = some (.var 31) ∧ lf.S.reg .rbx = some (.var 26) ∧ lf.S.reg .rdi = some (.var 27) ∧ lf.S.reg .r10 = some (.var 30) ∧ lf.S.reg .r11 = some (.var 29)) → Mark' h z.data :=
      fun z lf hl hK h1 ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ ↦ H.next hK h1.1 h1.2 ⟨go_reg hl .r12 _ e1 rfl, go_reg hl .rbp _ e2 rfl, go_reg hl .r14 _ e3 rfl, go_reg hl .r15 _ e4 rfl, go_reg hl .rbx _ e5 rfl, go_reg hl .rdi _ e6 rfl, go_reg hl .r10 _ e7 rfl, go_reg hl .r11 _ e8 rfl⟩ (Nat.le_of_lt hh)
    have one : ∀ (z : MachineState) (lf : Leaf), lf.Holds (atC.envAt k g st.data) k z → lf.S.reg .rax = some (.bin .merge .W8 elemIx (.lit 1)) → nonzero a c h = true → Sym.byteOf (UnOp.trunc.apply .W8 (reg z.data .rax)) 0 = if anyOn a (claimsOf a j) h then 1 else 0 := fun z lf hl he hf ↦ by
      rw [go_reg hl .rax _ he rfl, found hf]
      exact (merge_byte _ _).trans (show Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide)
    refine built_go E H.pat.built [] (fun _ hb ↦ (nomatch hb)) wC hrs ⟨hs1, hs2, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl ⟨rsi, r9, rcx, H.pat.rbp, H.pat.r14, r8, H.rbx, H.rdi, H.pat.r12, H.r11, H.r10, H.pat.r15, trivial⟩
      ⟨word_in (n := 16) (H.pat.built.word (o := 24) (v := blocks a) List.mem_cons_self) (natW (by omega)), ?_, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨trivial, rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩ hs
      ⟨fun z hl _ _ ↦ absurd (ce.symm.trans hl.2.1.1) (by decide), fun z hl _ _ ↦ absurd (c1.symm.trans hl.2.1.1) (by decide), fun z hl _ _ ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, fun z hl hz' hK ↦ ?_, trivial⟩
    · exact word_of (natW (by omega)) (by
        show WordAt _ (off cp (8 * t) + 0#64) 8 _
        rw [BitVec.add_zero]
        exact wordAt_of_usizeAt hct)
    · show BinOp.add.apply .W64 cp (BitVec.ofNat 64 (8 * t)) = off cp (8 * t) + BitVec.ofInt 64 0
      rw [int0, addW]
    · show BinOp.add.apply .W64 (off gp (24 * h)) (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (openLane a - 10))) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 (openLane a - 10))) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [int0, eix, mulW (BitVec.ofNat 64 (c * blocks a)), ← BitVec.ofNat_mul, addW (BitVec.ofNat 64 (c * blocks a)), ← BitVec.ofNat_add, mulW, ← BitVec.ofNat_mul, addW]
      show off (off gp (24 * h)) _ = _
      rw [off_off]
      congr 1
      omega
    · have h0 : (!CmpOp.ult.apply .W64 _ _ && !CmpOp.eq.apply .W64 _ _) = true := hl.2.1.1
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h0
      rcases c2 with c2 | c2
      · exact absurd (c2.symm.trans h0.1) (by decide)
      · exact absurd (c2.symm.trans h0.2) (by decide)
    · exact .done _ ⟨hz', hl.2.2, go z _ hl hK (by decide +kernel) (by decide +kernel), one z _ hl (by decide +kernel) (by rw [hnz, nt t0 hl.2.1.1]; rfl)⟩
    · exact .done _ ⟨hz', hl.2.2, go z _ hl hK (by decide +kernel) (by decide +kernel), one z _ hl (by decide +kernel) (by rw [hnz, nt t1 hl.2.1.1, Bool.and_false]; rfl)⟩
    · have e2 : z2 = true := t2.symm.trans hl.2.1.1
      have e1 : (!z1) = false := t1 ▸ hl.2.1.2.1
      have e0 : (!z0) = false := t0 ▸ hl.2.1.2.2.1
      have hzd : nonzero a c h = false := by
        rw [hnz, e2]
        revert e0 e1
        cases z0 <;> cases z1 <;> decide
      obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
      have hpb : ∀ b ∈ vecBlock st.data.dmem (ofr m0 5296) 120, b ∈ own := fun b hb ↦ (H.pat.built.pats b (Claims.vec_block hb)).1
      have hkp : OwnSame own st.data.dmem z.data.dmem := k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩
      have hv2 : VecOfAt z.data.dmem (off (off pp (120 * j)) 24) cp 8 8 (UsizeAt z.data.dmem) (claimsOf a j) :=
        vec_keep_plain hv ((elem_same H.pat.pats (hkp.sub hpb) H.pat.lt).sub (by decide)) (hkp.sub fun b hb ↦ (hcb b hb).1) fun _ _ h hx ↦ h.usize hx
      refine ih (t + 1) (by omega) ht (fun i hi hi' ↦ ?_) z (go z _ hl hK (by decide +kernel) (by decide +kernel)) hv2 (go_reg hl .rcx (.var 22) (by decide +kernel) rfl) (go_reg hl .rsi (.var 20) (by decide +kernel) rfl)
        (go_reg hl .r9 (.bin .add .W64 (.lit 8) (.var 21)) (by decide +kernel) ?_) (go_reg hl .r8 (.var 25) (by decide +kernel) rfl) hl.2.2 hz'
      · by_cases hx : i < t
        · exact hz i hi hx
        · obtain rfl : i = t := by omega
          rw [hce]
          exact hzd
      · show BinOp.add.apply .W64 (BitVec.ofNat 64 8) (BitVec.ofNat 64 (8 * t)) = _
        rw [addW, ← BitVec.ofNat_add, Nat.add_comm]
        rfl
    · have e2 : z2 = false := t2.symm.trans hl.2.1.1
      exact .done _ ⟨hz', hl.2.2, go z _ hl hK (by decide +kernel) (by decide +kernel), one z _ hl (by decide +kernel) (by rw [hnz, e2, Bool.and_false]; rfl)⟩

/-- **The byte of block `h`**, from directive 3134 to the next block at 3134, or to 3165. -/
theorem mark_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hh : h < blocks a) (H : Mark' h st.data) (rax : reg st.data .rax = BitVec.ofNat 64 (blocks a)) (hpc : st.pc = Host.addrOf (k + 3134))
    (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ Mark' (h + 1) z.data ∧ ((z.pc = Host.addrOf (k + 3165) ∧ h + 1 = blocks a) ∨ (z.pc = Host.addrOf (k + 3134) ∧ h + 1 < blocks a ∧ reg z.data .rax = BitVec.ofNat 64 (blocks a)))) st := by
  obtain ⟨hb63, hbp, hbl, hrl, hrb, -⟩ := sizes E hn
  obtain ⟨cp, hv, hcb⟩ := H.pat.claims
  have hB := kept_clr E.home (by have := E.stack; have hF : openFrame = 18056 := rfl; omega) H.pat.built.mid.kept
  have hpb : ∀ b ∈ vecBlock st.data.dmem (ofr m0 5296) 120, b ∈ own := fun b hb ↦ (H.pat.built.pats b (Claims.vec_block hb)).1
  obtain ⟨-, -, -, -, hsp⟩ := elem_seen E H.pat.built.mid.kept H.pat.pats hpb H.pat.lt (by decide)
  have w1 := wordAt_of_usizeAt hv.2.1
  have w2 := wordAt_of_usizeAt hv.2.2.1
  rw [show off (off (off pp (120 * j)) 24) 8 = off (off pp (120 * j)) 32 from off_off _ _ _] at w1
  rw [show off (off (off pp (120 * j)) 24) 16 = off (off pp (120 * j)) 40 from off_off _ _ _] at w2
  have hlen : (claimsOf a j).length < 2 ^ 61 := by
    have hN := hv.2.2.2.2.2.1
    unfold NoWrap at hN
    have : cp.toNat ≠ 0 := fun h ↦ hv.2.2.2.1 (BitVec.eq_of_toNat_eq h)
    omega
  let g := ghosts m0 openFrame [off pp (120 * j), BitVec.ofNat 64 (blocks a), q, BitVec.ofNat 64 h, gp, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), a.stackVec, cp, BitVec.ofNat 64 (claimsOf a j).length]
  have hrs : atH.regions g = frameReg m0 openFrame 16 :: [(off pp (120 * j), 120)] := rfl
  have ce : CmpOp.ult.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (blocks a)) = true := by rw [ultN (by omega) (by omega)]; exact decide_eq_true hh
  have r12 : reg st.data .r12 = off pp (120 * j) + BitVec.ofInt 64 0 := H.pat.r12.trans (int0 _).symm
  have r11 : reg st.data .r11 = off pp (120 * j) + BitVec.ofInt 64 120 := H.r11.trans (off_off _ _ _).symm
  refine Eventually.bind (show Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3128) ∧ Mark' h z.data ∧ Sym.byteOf (UnOp.trunc.apply .W8 (reg z.data .rax)) 0 = if anyOn a (claimsOf a j) h then 1 else 0) st from ?_) fun y ⟨hy, hpy, H2, hax⟩ ↦ ?_
  · refine built_go E H.pat.built [] (fun _ hb ↦ (nomatch hb)) wH hrs ⟨hsp, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨rax, H.rbx, r12, r11, H.rdi, H.r10, H.pat.rbp, H.pat.r14, H.pat.r15, trivial⟩ ⟨w1, word_of (natW (by omega)) w2, trivial⟩ trivial trivial trivial trivial
      ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
    · exact absurd hl.2.1.2.1 (by show (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (blocks a))) ≠ true; rw [ce]; decide)
    · exact absurd hl.2.1.2.1 (by show (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 (blocks a))) ≠ true; rw [ce]; decide)
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
    have hkp : OwnSame own st.data.dmem z.data.dmem := k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩
    have hv2 : VecOfAt z.data.dmem (off (off pp (120 * j)) 24) cp 8 8 (UsizeAt z.data.dmem) (claimsOf a j) :=
      vec_keep_plain hv ((elem_same H.pat.pats (hkp.sub hpb) H.pat.lt).sub (by decide)) (hkp.sub fun b hb ↦ (hcb b hb).1) fun _ _ h hx ↦ h.usize hx
    have H2 : Mark' h z.data := H.next hK (by decide +kernel) (by decide +kernel) ⟨(go_reg hl .r12 (.ptr 1 0) (by decide +kernel) rfl).trans (int0 _), go_reg hl .rbp (.var 23) (by decide +kernel) rfl, go_reg hl .r14 (.var 24) (by decide +kernel) rfl, go_reg hl .r15 (.var 25) (by decide +kernel) rfl,
      go_reg hl .rbx (.var 20) (by decide +kernel) rfl, go_reg hl .rdi (.var 21) (by decide +kernel) rfl, go_reg hl .r10 (.var 22) (by decide +kernel) rfl, (go_reg hl .r11 (.ptr 1 120) (by decide +kernel) rfl).trans (off_off _ _ _)⟩ (Nat.le_of_lt hh)
    refine scan E hn hh _ 0 rfl (Nat.zero_le _) (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) z H2 hv2 (go_reg hl .rcx (.var 26) (by decide +kernel) rfl) (go_reg hl .rsi (.bin .shl .W64 (.var 27) (.lit 3)) (by decide +kernel) ?_) (go_reg hl .r9 (.lit 0) (by decide +kernel) rfl)
      (go_reg hl .r8 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 2))) (.lit 8))) (by decide +kernel) ?_) hl.2.2 hz
    · exact (shl_lit _ (by decide)).trans (by rw [Nat.mul_comm]; rfl)
    · show BinOp.add.apply .W64 gp (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 h) (BinOp.mul.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [mulW (BitVec.ofNat 64 h), ← BitVec.ofNat_mul, addW (BitVec.ofNat 64 h), ← BitVec.ofNat_add, mulW, ← BitVec.ofNat_mul, addW, show (h + h * 2) * 8 = 24 * h by omega]
  have hqo : (q, blocks a) ∈ own := H2.pat.built.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hlq := own_live H2.pat.built.mid.kept hqo
  simp only at hlq
  have hs := clr_own E (kept_clr E.home (by have := E.stack; have hF : openFrame = 18056 := rfl; omega) H2.pat.built.mid.kept) hqo (o := h) (n := 1) (by simp only; omega) (by decide)
  let g2 := ghosts m0 openFrame [off q h, reg y.data .rax, q, BitVec.ofNat 64 h, off pp (120 * j), off pp (120 * j + 120), gp, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), a.stackVec, BitVec.ofNat 64 (blocks a)]
  have hrs2 : atB.regions g2 = frameReg m0 openFrame 16 :: [(off q h, 1)] := rfl
  have hinc : BinOp.add.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (h + 1) := by rw [addW, ← BitVec.ofNat_add]
  have hW : WritesIn atB g2 [(q, blocks a)] [(1, 0, 1)] := fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    refine ⟨by decide, _, List.mem_cons_self, fun q' hq ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    show InRange q (blocks a) (off q h + BitVec.ofNat 64 t)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have fin : ∀ z cs stp, (⟨cs, wB.S0, stp⟩ : Leaf).Holds (atB.envAt k g2 y.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(q, blocks a)] atB g2 ⟨cs, wB.S0, stp⟩ y.data z.data → Mark' (h + 1) z.data := fun z cs stp hl hK ↦ by
    have B3 := H2.pat.built.leaf (more' := patWords a pw gp pp) hK (fun _ h ↦ h) [(1, 0, 1)] (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) hW (by decide +kernel) rfl (fun _ h ↦ h)
    obtain ⟨-, -, k3⟩ := hK (o := 8) (f' := openFrame) [(1, 0, 1)] (by dsimp only; decide +kernel) (Nat.add_comm _ _) (by dsimp only; decide +kernel) hW
    refine ⟨⟨B3, H2.pat.size, H2.pat.count, go_reg hl .r12 (.var 22) (by dsimp only; decide +kernel) rfl, go_reg hl .rbp (.var 25) (by dsimp only; decide +kernel) rfl, go_reg hl .r14 (.var 26) (by dsimp only; decide +kernel) rfl, go_reg hl .r15 (.var 27) (by dsimp only; decide +kernel) rfl⟩, fun i hi ↦ ?_,
      go_reg hl .rbx (.var 20) (by dsimp only; decide +kernel) rfl, go_reg hl .rdi (.bin .add .W64 (.var 21) (.lit 1)) (by dsimp only; decide +kernel) hinc, go_reg hl .r10 (.var 24) (by dsimp only; decide +kernel) rfl, go_reg hl .r11 (.var 23) (by dsimp only; decide +kernel) rfl⟩
    by_cases hi' : i < h
    · refine boolAt_keep (fun t ht ↦ ?_) (H2.marks i hi')
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      rw [show off q i + BitVec.ofNat 64 0 = off q i from BitVec.add_zero _]
      refine k3 _ (H2.pat.built.mid.kept.own_stk E.home hqo (inRange_lt' (by simp only; omega))) fun p hp _ b' n hb' hx ↦ ?_
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨u, hu, hy⟩ := range_ex hx
      have hy : q + BitVec.ofNat 64 i = q + BitVec.ofNat 64 h + BitVec.ofNat 64 u := hy
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hy
      have := Claims.off_inj hy (by omega) (by omega)
      omega
    · obtain rfl : i = h := by omega
      have hb := go_byte hl (r := 1) (o := 0) (i := 0) (n := 1) (b := off q i) rfl (by decide) (v := .un .trunc .W8 (.var 19)) (by dsimp only; decide +kernel)
      have hb := hb.trans (congrArg some hax)
      intro u hu
      obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
      exact hb
  have ceq : CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 (blocks a)) = decide (h + 1 = blocks a) := by rw [hinc, eqN (by omega) (by omega)]
  refine built_go E H2.pat.built [(q, blocks a)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hqo) wB hrs2 ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpy rfl ⟨rfl, H2.rbx, H2.rdi, H2.pat.r12, H2.r11, H2.r10, H2.pat.rbp, H2.pat.r14, H2.pat.r15, trivial⟩
    ⟨word_in (n := 16) (H2.pat.built.word (o := 24) (v := blocks a) List.mem_cons_self) (natW (by omega)), trivial⟩ trivial ⟨?_, trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ hy ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · show BinOp.add.apply .W64 q (BitVec.ofNat 64 h) = off q h + BitVec.ofInt 64 0
    rw [int0, addW]
  · exact .done _ ⟨hz, fin z _ _ hl hK, .inl ⟨hl.2.2, of_decide_eq_true (ceq.symm.trans hl.2.1.1)⟩⟩
  · have := of_decide_eq_false (ceq.symm.trans hl.2.1.1)
    exact .done _ ⟨hz, fin z _ _ hl hK, .inr ⟨hl.2.2, by omega, go_reg hl .rax (.var 28) (by dsimp only; decide +kernel) rfl⟩⟩

/-- **All bytes of pattern `j`**, from directive 3134 to 3165. -/
theorem marks_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) : ∀ (n h : Nat), blocks a - h = n → h < blocks a → ∀ st : MachineState, Mark' h st.data → reg st.data .rax = BitVec.ofNat 64 (blocks a) →
    st.pc = Host.addrOf (k + 3134) → Reaches s0 st → Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3165) ∧ Mark' (blocks a) z.data) st := fun n ↦ by
  induction n with
  | zero => exact fun h h1 h2 ↦ absurd h1 (by omega)
  | succ n ih =>
    intro h h1 h2 st H rax hpc hr
    refine (mark_step E hn h2 H rax hpc hr).bind fun z ⟨r1, H2, hx⟩ ↦ ?_
    rcases hx with ⟨p1, he⟩ | ⟨p1, hlt, rax2⟩
    · exact .done _ ⟨r1, p1, he ▸ H2⟩
    · exact ih (h + 1) (by omega) hlt z H2 rax2 p1 r1

end

#guard_axioms marks_all

end ProverAsm.Whir.Open.Active
