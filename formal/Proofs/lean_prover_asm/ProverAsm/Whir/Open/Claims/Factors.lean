module

public import ProverAsm.Whir.Open.Claims.Calls
import all ProverAsm.Whir.Open.Claims.Walks
import all ProverAsm.Whir.Open.Checks.Spec
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Runtime.Fragment
import ProverAsm.Whir.X64.FoldRows.Out
import ProverAsm.Whir.Open.Target.Middle
import Std.Tactic.BVDecide
import ProverAsm.Heavy

/-!
# A claim's factors (x86-64)

`factors_all`: from directive 2584, claim `i` next, to 2644, its factors in a block of their own (`AtFacs`), or to a refused allocation. `claim_data` reads the claim from the arguments; `factor_step` writes one factor.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Checks
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- **The claim in the arguments**, in the memory `d`: its 56 bytes at `claimPtr a i`, its point at `p`. -/
structure ClaimIn (S : Nat) (m0 : MachineData) (a : OpenArgs) (i : Nat) (p : BitVec 64) (d : DataMem) : Prop where
  seen : Seen S m0 16 d (claimPtr a i, 56)
  ptr : WordAt d (off (claimPtr a i) 8) 8 p.toNat
  len : WordAt d (off (claimPtr a i) 16) 8 (claimAt a i).lowPoint.length
  offset : WordAt d (off (claimPtr a i) 24) 8 (claimAt a i).offset
  point : ∀ j (h : j < (claimAt a i).lowPoint.length), Seen S m0 16 d (off p (24 * j), 24) ∧ EAt d (off p (24 * j)) (claimAt a i).lowPoint[j]

/-- **Directive 2644**: the factors of claim `i` are in the block `b`. -/
structure AtFacs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (loopTerms a i) (claimsAfter a i).2.1.toList (claimWords a pw i) m
  facs : ∀ j (h : j < (facs a i).length), FactorAt m.dmem (off b (32 * j)) (facs a i)[j]
  align : b.toNat % 8 = 0
  rbx : reg m .rbx = b
  r15 : reg m .r15 = a.stackVec

/-- **Directive 2636**: the first `j` factors are written. -/
structure AtFac [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b p : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (loopTerms a i) (claimsAfter a i).2.1.toList (claimWords a pw i) m
  facs : ∀ l (h : l < (facs a i).length), l < j → FactorAt m.dmem (off b (32 * l)) (facs a i)[l]
  rax : reg m .rax = off b (32 * j + 2)
  rcx : reg m .rcx = BitVec.ofNat 64 j
  rdi : reg m .rdi = ofr m0 646
  r12 : reg m .r12 = BitVec.ofNat 64 (claimAt a i).lowPoint.length
  rbp : reg m .rbp = BitVec.ofNat 64 (claimAt a i).offset
  r14 : j < (claimAt a i).lowPoint.length → reg m .r14 = off p (24 * j)
  rbx : reg m .rbx = b
  r15 : reg m .r15 = a.stackVec

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b p : BitVec 64}

/-- The low byte of a value that was merged into a register. -/
theorem merge_byte (x y : BitVec 64) : Sym.byteOf (UnOp.trunc.apply .W8 (BinOp.merge.apply .W8 x y)) 0 = Sym.byteOf y 0 := by
  have h8 : ∀ z : BitVec 8, BitVec.setWidth 8 (x.replaceLow z) = z := fun z ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    show (_ && (BitVec.append _ z).getLsbD i) = _
    rw [show (BitVec.append (x.drop 8) z) = x.drop 8 ++ z from rfl, BitVec.getLsbD_append]
    simp [hi, show i < 64 by omega]
  show Sym.byteOf (BitVec.setWidth 64 (BitVec.setWidth 8 (x.replaceLow (BitVec.setWidth 8 y)))) 0 = _
  rw [h8]
  unfold Sym.byteOf
  apply UInt8.toNat_inj.mp
  simp

theorem bit_lit {x j : Nat} (hx : x < 2 ^ 64) (hj : j < 64) : CmpOp.bit.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 j) = x.testBit j := by
  show (NativeRustcX64.Sym.low .W64 _).getLsbD ((NativeRustcX64.Sym.low .W64 _).toNat % 64) = _
  rw [low64', low64', natW (by omega), Nat.mod_eq_of_lt hj, BitVec.getLsbD, natW hx]

/-- **The claim is as at the entry.** -/
theorem claim_data (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hi : i < a.rest.length) : ∃ p, (claimAt a i).lowPoint.length ≤ a.μ ∧ (claimAt a i).offset < 2 ^ 64 ∧
    ∀ {m : MachineData} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}, CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m →
      ClaimIn S m0 a i p m.dmem ∧ ∀ j < (claimAt a i).lowPoint.length, ∀ b ∈ own, ∀ q, InRange (off p (24 * j)) 24 q → ¬ InRange b.1 b.2 q := by
  have hE := E.pre
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hcw, hcl, hcs⟩, hsl, -⟩ := id hE
  have hjm : i < (a.rest.map (pointOf a.μ)).length := by rw [List.length_map]; exact hi
  obtain ⟨⟨hv, hpt⟩, hoff, hval⟩ := hcs i hjm (by omega)
  rw [List.getElem_map] at hv hoff hval hpt
  have hfit := (claim_fits (hsl _ (List.getElem_mem hi))).1
  have hcl' : i < a.claimPtrs.length := by omega
  have e1 : (pointOf a.μ a.rest[i]).lowPoint = (claimAt a i).lowPoint := by
    unfold claimAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; cases a.rest[i] <;> rfl
  have e2 : (pointOf a.μ a.rest[i]).offset = (claimAt a i).offset := by
    unfold claimAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; cases a.rest[i] <;> rfl
  have hp : 0 < (claimAt a i).lowPoint.length → (a.claimPtrs[i], 24 * (claimAt a i).lowPoint.length) ∈ a.regions.tail := fun h0 ↦ by
    have : (a.claimPtrs[i], a.rest[i]) ∈ List.zip a.claimPtrs a.rest := List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hcl', List.getElem?_eq_getElem hi⟩⟩
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, this, ?_⟩, decide_eq_true (by simp only; omega)⟩)
    simp only [e1]
  have hq : (a.claims, stackClaimBytes * a.rest.length) ∈ a.regions.tail := by simp [OpenArgs.regions]
  rw [e1] at hv hpt hfit
  rw [e2] at hoff
  generalize a.claimPtrs[i] = p at hv hpt hp
  generalize (pointOf a.μ a.rest[i]).value = val at hval
  have hmc : Mapped m0.dmem (claimPtr a i) 56 := mapped_words (n := 7) fun i hi ↦ by
    by_cases h3 : i < 3
    · exact vec_mapped hv h3
    · by_cases h4 : i = 3
      · subst h4
        exact usize_mapped hoff
      · have hb := ProverAsm.Transcript.X64Tier.BytesAt.mapped hval
        rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length] at hb
        intro t ht
        have := hb (8 * (i - 4) + t) (by omega)
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
        rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + t = 32 + (8 * (i - 4) + t) by omega]
  have hw1 : NoWrap a.claims (stackClaimBytes * a.rest.length) := arg_noWrap hE hq
  have hw := hw1
  unfold NoWrap stackClaimBytes at hw
  have e' : (claimPtr a i).toNat = a.claims.toNat + 56 * i := toNat_add_ofNat _ _ (by omega)
  have hw' : NoWrap (claimPtr a i) 56 := by unfold NoWrap; omega
  have hsub : ∀ q, InRange (claimPtr a i) 56 q → InRange a.claims (stackClaimBytes * a.rest.length) q := fun q hq ↦ by
    have := (inRange_iff hw').mp hq
    exact (inRange_iff hw1).mpr (by unfold stackClaimBytes; omega)
  have hmp : Mapped m0.dmem p (24 * (claimAt a i).lowPoint.length) := fun j hj ↦ by
    have hl : ((claimAt a i).lowPoint.flatMap LeanVM.Parameters.E.toBytes).length = 24 * (claimAt a i).lowPoint.length := length_flat _ fun x _ ↦ NativeProver.Transcript.length_toBytes x
    rw [hpt.2 j (by omega)]; rfl
  refine ⟨p, hfit, hoff.1, fun {m σ' lines own} hk ↦ ?_⟩
  have hB := kept_clr E.home (by have := E.stack; have : openFrame = 18056 := rfl; omega) hk
  have key : ∀ j < 56, m.dmem.get? (off (claimPtr a i) j) = m0.dmem.get? (off (claimPtr a i) j) := fun j hj ↦ clr_keep E hB hq (hmc j hj) (hsub _ (inRange_lt' hj))
  have wd : ∀ {o v : Nat}, o + 8 ≤ 56 → UsizeAt m0.dmem (off (claimPtr a i) o) v → WordAt m.dmem (off (claimPtr a i) o) 8 v := fun {o v} ho hu ↦ (wordAt_of_usizeAt hu).of_agree fun j hj ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact key _ (by omega)
  obtain ⟨cap, hc, h8, h16, -⟩ := hv
  have seenP : ∀ j (h : j < (claimAt a i).lowPoint.length), Seen S m0 16 m.dmem (off p (24 * j), 24) := fun j hj ↦ (clr_arg E hB (hp (by omega)) (by simp only; omega) hmp).part (by simp only; omega) (by decide)
  have inP : ∀ j (h : j < (claimAt a i).lowPoint.length) q, InRange (off p (24 * j)) 24 q → InRange p (24 * (claimAt a i).lowPoint.length) q := fun j hj q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  refine ⟨⟨?_, wd (by decide) h8, wd (by decide) h16, wd (by decide) hoff, fun j hj ↦ ⟨seenP j hj, ?_⟩⟩, fun j hj b hb q hq hx ↦ ?_⟩
  · refine clr_back hB (?_ : Seen S m0 16 _ _)
    obtain ⟨hz, -⟩ := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1).1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail hq)))
    refine ⟨Nat.zero_lt_succ _, hw', fun j hj ↦ ?_, fun q hq' ↦ Fragment.not_scratchRet_of_offStack hrt.1 hz (hsub q hq'), fun i hi hq' ↦
      (E.img.arg.2 _ (inRange_lt' hi)).2.2.1 ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail hq))), hsub _ hq'⟩⟩
    rw [clr_ne (arg_byte hE hq (hsub _ (inRange_lt' hj))).2.2.2.2.1]
    exact (key j hj).symm ▸ hmc j hj
  · have h1 := esBytes_get hpt.2 hj
    exact fun t ht ↦ (clr_keep E hB (hp (by omega)) (by rw [h1 t ht]; rfl) (inP j hj _ (inRange_lt' (by rwa [NativeProver.Transcript.length_toBytes] at ht)))).trans (h1 t ht)
  · exact arg_own hE hk (hp (by omega)) (mapped_keep hmp (inP j hj q hq)) (inP j hj q hq) hb hx

/-- **One factor.** -/
theorem factor_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {j : Nat} (hj : j < a.μ)
    (hp : ∀ {m : MachineData} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}, CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m →
      ClaimIn S m0 a i p m.dmem ∧ ∀ j < (claimAt a i).lowPoint.length, ∀ b ∈ own, ∀ q, InRange (off p (24 * j)) 24 q → ¬ InRange b.1 b.2 q) (hoff : (claimAt a i).offset < 2 ^ 64) (hle : (claimAt a i).lowPoint.length ≤ a.μ)
    (h : AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b p j st.data) (hpc : st.pc = Host.addrOf (k + 2636)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2644) ∧ j + 1 = a.μ) ∨ (z.pc = Host.addrOf (k + 2636) ∧ j + 1 < a.μ)) ∧
      AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b p (j + 1) z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hb : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hB := kept_clr E.home (by omega) B.mid.kept
  have hsb : Seen S m0 16 st.data.dmem (off b (32 * j), 32) := clr_own E hB hb (by simp only; omega) (by decide)
  have hbw := (own_live B.mid.kept hb).2.2.2.2.2
  simp only at hbw
  have inB : ∀ q, InRange (off b (32 * j)) 32 q → InRange b (32 * a.μ) q := fun q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hlen := facs_length a i
  have hget : ∀ h, (facs a i)[j]'h = match (claimAt a i).lowPoint[j]? with | some p => .eq p | none => .fixed ((claimAt a i).offset.testBit j) := fun h ↦ by
    simp only [facs, pointFactors, List.getElem_map, List.getElem_range]
    rfl
  have ed : BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by rw [addW, ← BitVec.ofNat_add]
  have e25 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.μ) (BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) = decide (j + 1 = a.μ) := by
    rw [ed, eqN (by omega) (by omega)]
    exact decide_eq_decide.mpr eq_comm
  have e2 : off (off b (32 * j)) 34 = off b (32 * (j + 1) + 2) := by rw [off_off, show 32 * j + 34 = 32 * (j + 1) + 2 by omega]
  -- What the two ways share: the block's other factors and the state.
  have fin : ∀ {A : Cut2} {g : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} {lf : Leaf} {z : MachineState} (hrs : A.regions g = frameReg m0 openFrame 16 :: (off b (32 * j), 32) :: rs)
      (_ : lf.Holds (A.envAt k g st.data) k z) (_ : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(b, 32 * a.μ)] A g lf st.data z.data) (_ : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
      (_ : writesWithin lf.S [(1, 0, 32), (0, 654, 678)] = true),
      Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (loopTerms a i) (claimsAfter a i).2.1.toList (claimWords a pw i) z.data ∧
        ∀ l (h : l < (facs a i).length), l < j → FactorAt z.data.dmem (off b (32 * l)) (facs a i)[l] := fun {A g rs lf z} hrs hl hK hsp hw ↦ by
    have hwr : WritesIn A g [(b, 32 * a.μ)] [(1, 0, 32), (0, 654, 678)] := fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
        rw [hrs] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨Nat.le_refl _, _, List.mem_cons_self, inB⟩
      · exact .inl ⟨rfl, by decide⟩
    refine ⟨B.leaf hK (fun _ h ↦ h) _ hsp hw hwr (by decide +kernel) rfl (fun _ h ↦ h), fun l hl' hlj ↦ factorAt_keep (fun t ht ↦ ?_) (h.facs l hl' hlj)⟩
    obtain ⟨-, -, k3⟩ := hK (o := 8) (f' := openFrame) _ hsp (Nat.add_comm _ _) hw hwr
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine k3 _ (B.mid.kept.own_stk E.home hb (inRange_lt' (by simp only; omega))) fun p hp h0 b' n hb' hx ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hrs] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨t', ht', he⟩ := range_ex hx
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at he
      have := congrArg (fun x : BitVec 64 ↦ (x - b).toNat) he
      simp only [BitVec.add_comm b, BitVec.add_sub_cancel] at this
      rw [natW (by omega), natW (by omega)] at this
      omega
    · exact h0 rfl
  by_cases hc : j < (claimAt a i).lowPoint.length
  · obtain ⟨hd, hap⟩ := hp B.mid.kept
    obtain ⟨hsp, hpt⟩ := hd.point j hc
    generalize hx : (claimAt a i).lowPoint[j] = x at hpt
    have hpe : EsAt st.data.dmem (off p (24 * j)) [x] := ⟨hsp.noWrap, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hpt⟩
    have hw := fun l ↦ Target.es_word hpe (i := 0) (by simp) l
    let g := ghosts m0 openFrame [off b (32 * j), off p (24 * j), BitVec.ofNat 64 j, BitVec.ofNat 64 (claimAt a i).lowPoint.length, BitVec.ofNat 64 (claimAt a i).offset, b, a.stackVec, BitVec.ofNat 64 a.μ, (x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane]
    have hrs : tFe.regions g = frameReg m0 openFrame 16 :: [(off b (32 * j), 32), (off p (24 * j), 24)] := rfl
    have hcl : CmpOp.ult.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 (claimAt a i).lowPoint.length) = true := by rw [ultW, natW (by omega), natW (by omega)]; exact decide_eq_true hc
    refine built_go E B [(b, 32 * a.μ)] (fun _ h ↦ List.mem_singleton.mp h ▸ hb) wFe hrs ⟨hsb, hsp, trivial⟩ (List.pairwise_pair.mpr (Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hsb.noWrap hsp.noWrap fun q h1 h2 ↦ hap j hc _ hb q h2 (inB q h1)))
      hpc rfl ⟨h.rax.trans (by rw [← off_off]; rfl), h.rcx, h.r12, h.rbp, h.rdi.trans (Blocks.ofr_ptr 646).symm, (h.r14 hc).trans (int0 _).symm, h.rbx, h.r15, trivial⟩
      ⟨word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), hw 0, hw 1, hw 2, trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ hr
      ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ ?_, trivial⟩
    rotate_left 2
    · exact absurd (hcl.symm.trans hl.2.1.2.1) (by decide)
    · exact absurd (hcl.symm.trans hl.2.1.2.1) (by decide)
    all_goals
      obtain ⟨h1, h2⟩ := fin hrs hl hK (by decide +kernel) (by decide +kernel)
      have h3 := e25.symm.trans hl.2.1.1
      refine .done _ ⟨hz, ?_, h1, fun l hl' hlj ↦ ?_, go_reg hl .rax (.ptr 1 34) (by decide +kernel) e2, go_reg hl .rcx (.bin .add .W64 (.var 20) (.lit 1)) (by decide +kernel) ed, go_reg hl .rdi (.ptr 0 654) (by decide +kernel) (Blocks.ofr_ptr 646),
        go_reg hl .r12 (.var 21) (by decide +kernel) rfl, go_reg hl .rbp (.var 22) (by decide +kernel) rfl, fun _ ↦ go_reg hl .r14 (.ptr 2 24) (by decide +kernel) (off_off _ _ _), go_reg hl .rbx (.var 23) (by decide +kernel) rfl, go_reg hl .r15 (.var 24) (by decide +kernel) rfl⟩
      · first | exact .inl ⟨hl.2.2, of_decide_eq_true h3⟩ | exact .inr ⟨hl.2.2, by have := of_decide_eq_false h3; omega⟩
      · by_cases hlj' : l < j
        · exact h2 l hl' hlj'
        · obtain rfl : l = j := by omega
          rw [hget, List.getElem?_eq_getElem hc, hx]
          refine ⟨fun t ht ↦ ?_, ?_⟩
          · obtain rfl : t = 0 := by simpa using ht
            exact (go_byte hl (r := 1) (o := 0) rfl (by decide) (v := .un .trunc .W8 (.bin .merge .W8 (.reg .rsi) (.lit 1))) (i := 0) (by decide +kernel)).trans (congrArg some ((merge_byte _ _).trans (show Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide)))
          · have w0 := go_dig hl (r := 1) (o := 8) rfl (.var 26) (by decide +kernel) (x := (x.limb 0).lane) rfl
            have w1 := go_dig hl (r := 1) (o := 16) rfl (.var 27) (by decide +kernel) (x := (x.limb 1).lane) rfl
            have w2 := go_dig hl (r := 1) (o := 24) rfl (.var 28) (by decide +kernel) (x := (x.limb 2).lane) rfl
            refine ProverAsm.Whir.X64.FoldRows.eAt_of_limbs fun l ↦ ?_
            rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
            match l with
            | 0 => exact usizeAt_of_wordAt w0 (BitVec.isLt _)
            | 1 => exact usizeAt_of_wordAt w1 (BitVec.isLt _)
            | 2 => exact usizeAt_of_wordAt w2 (BitVec.isLt _)
  · have hcl : CmpOp.ult.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 (claimAt a i).lowPoint.length) = false := by rw [ultW, natW (by omega), natW (by omega)]; exact decide_eq_false hc
    let g := ghosts m0 openFrame [off b (32 * j), BitVec.ofNat 64 j, BitVec.ofNat 64 (claimAt a i).lowPoint.length, BitVec.ofNat 64 (claimAt a i).offset, reg st.data .r14, b, a.stackVec, BitVec.ofNat 64 a.μ]
    have hrs : tFx.regions g = frameReg m0 openFrame 16 :: [(off b (32 * j), 32)] := rfl
    refine built_go E B [(b, 32 * a.μ)] (fun _ h ↦ List.mem_singleton.mp h ▸ hb) wFx hrs ⟨hsb, trivial⟩ (List.pairwise_singleton _ _)
      hpc rfl ⟨h.rax.trans (by rw [← off_off]; rfl), h.rcx, h.r12, h.rbp, h.rdi.trans (Blocks.ofr_ptr 646).symm, rfl, h.rbx, h.r15, trivial⟩
      ⟨word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hr
      ⟨fun z hl _ _ ↦ absurd (hcl.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
    all_goals
      obtain ⟨h1, h2⟩ := fin hrs hl hK (by decide +kernel) (by decide +kernel)
      have h3 := e25.symm.trans hl.2.1.1
      refine .done _ ⟨hz, ?_, h1, fun l hl' hlj ↦ ?_, go_reg hl .rax (.ptr 1 34) (by decide +kernel) e2, go_reg hl .rcx (.bin .add .W64 (.var 19) (.lit 1)) (by decide +kernel) ed, go_reg hl .rdi (.ptr 0 654) (by decide +kernel) (Blocks.ofr_ptr 646),
        go_reg hl .r12 (.var 20) (by decide +kernel) rfl, go_reg hl .rbp (.var 21) (by decide +kernel) rfl, fun h ↦ absurd h (by omega), go_reg hl .rbx (.var 23) (by decide +kernel) rfl, go_reg hl .r15 (.var 24) (by decide +kernel) rfl⟩
      · first | exact .inl ⟨hl.2.2, of_decide_eq_true h3⟩ | exact .inr ⟨hl.2.2, by have := of_decide_eq_false h3; omega⟩
      · by_cases hlj' : l < j
        · exact h2 l hl' hlj'
        · obtain rfl : l = j := by omega
          rw [hget, List.getElem?_eq_none (by omega)]
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · obtain rfl : t = 0 := by simpa using ht
            exact (go_byte hl (r := 1) (o := 0) rfl (by decide) (v := .lit 0) (i := 0) (by decide +kernel)).trans (congrArg some (show Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))
          · obtain rfl : t = 0 := by simpa using ht
            refine (congrArg _ (BitVec.add_zero _)).trans ((go_byte hl (r := 1) (o := 1) rfl (by decide) (v := .un .trunc .W8 (.bin .merge .W8 (.reg .rdx) (.ite (.cmp .bit .W64 (.var 21) (.var 19)) (.lit 1) (.lit 0)))) (i := 0) (by decide +kernel)).trans ?_)
            show some (Sym.byteOf (UnOp.trunc.apply .W8 (BinOp.merge.apply .W8 _ (if CmpOp.bit.apply .W64 (BitVec.ofNat 64 (claimAt a i).offset) (BitVec.ofNat 64 l) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) 0) = _
            rw [merge_byte, bit_lit hoff (by omega)]
            cases (claimAt a i).offset.testBit l <;> rfl

/-- **All factors of claim `i`**, from directive 2584 to 2644, or a refused `malloc`. -/
theorem factors_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hi : i < a.rest.length)
    (h : AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i st.data) (hpc : st.pc = Host.addrOf (k + 2584)) (hr : Reaches s0 st) (hn : a.rest.length + 1 ≤ maxStackedClaims) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨
      (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2644) ∧ ∃ σ2 b, AtFacs rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((b, 32 * a.μ) :: own) i b z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  obtain ⟨p, hle, hoff, hp⟩ := claim_data E hi
  have B := h.built
  have hB := kept_clr E.home (by omega) B.mid.kept
  obtain ⟨hd, -⟩ := hp B.mid.kept
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E hB hms
  have hq : (a.claims, stackClaimBytes * a.rest.length) ∈ a.regions.tail := by simp [OpenArgs.regions]
  have hap : Apart (claimPtr a i) 56 (gotAddr "malloc") 8 := by
    have h1 := arg_got E.pre B.mid.kept hq (by simp only [stackClaimBytes]; omega) hms
    have h2 := arg_noWrap E.pre hq
    unfold stackClaimBytes at h1 h2; unfold NoWrap at h2
    have e : (claimPtr a i).toNat = a.claims.toNat + 56 * i := toNat_add_ofNat _ _ (by simp only at h2; omega)
    unfold Apart at h1 ⊢
    simp only at h1
    omega
  have e24 : BinOp.and.apply .W64 (BitVec.ofNat 64 (32 * a.μ)) (BitVec.ofNat 64 (32 * a.μ)) = BitVec.ofNat 64 (32 * a.μ) := andW _
  have z24 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (32 * a.μ)) (BitVec.ofNat 64 (32 * a.μ))) (BitVec.ofNat 64 0) = false := by
    rw [e24, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  let g := ghosts m0 openFrame [claimPtr a i, gotAddr "malloc", BitVec.ofNat 64 i, a.stackVec, p, BitVec.ofNat 64 (claimAt a i).lowPoint.length, BitVec.ofNat 64 (claimAt a i).offset, BitVec.ofNat 64 (32 * a.μ)]
  have hrs : tT.regions g = frameReg m0 openFrame 16 :: [(claimPtr a i, 56), (gotAddr "malloc", 8)] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wT hrs ⟨hd.seen, hgot.1, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl ⟨h.r12, h.r14.trans (int0 _).symm, h.r15, trivial⟩
    ⟨hd.ptr, word_of (natW (by omega)) hd.len, word_of (natW hoff) hd.offset, (by show WordAt _ (gotAddr "malloc" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2),
      word_in (n := 16) (B.word (o := 24) (v := 32 * a.μ) (by simp [loopWords])) (natW (by omega)), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr
    ⟨fun z hl _ _ ↦ absurd (z24.symm.trans hl.2.1.2.1) (by decide), fun z hl _ _ ↦ absurd (z24.symm.trans hl.2.1.2.1) (by decide), fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 136, 144), (0, 40, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w32 := go_word hrs hl 32 (.var 20) (n := i) (by decide +kernel) (natW (by omega))
  have w128 := go_word hrs hl 128 (.ptr 1 0) (n := (claimPtr a i).toNat) (by decide +kernel) (congrArg BitVec.toNat (int0 _))
  have hdi : (reg z.data .rdi).toNat = 32 * a.μ := by rw [go_reg hl .rdi (.var 25) (by decide +kernel) rfl]; exact natW (by omega)
  refine go_malloc (calls := calls) (more' := loopWords a pw) E hmal hSr B hc (by decide +kernel) rfl (fun _ h ↦ h) hl.2.2.1 (i := 2595) hl.2.2.2 (malloc_site (by decide +kernel)) hdi (by omega) hz fun r σ2 hpc2 hsv _ hs2 hr2 hx ↦ ?_
  have w32' := hs2.word (by decide) (by decide) w32
  have w128' := hs2.word (by decide) (by decide) w128
  have sv : ∀ (g' : Reg64) (v : Sym) {x : BitVec 64}, calleeSaved g' = true → wT.S2.reg g' = some v → v.eval (tT.envAt k g st.data) = x → reg r.data g' = x := fun g' v _ hg h hx ↦ (hsv g' hg).trans (go_reg hl g' v h hx)
  have r14 := sv .r14 (.var 22) rfl (by decide +kernel) rfl
  have r12 := sv .r12 (.var 23) rfl (by decide +kernel) rfl
  have rbp := sv .rbp (.var 24) rfl (by decide +kernel) rfl
  have r15 := sv .r15 (.var 21) rfl (by decide +kernel) rfl
  have z23 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 a.μ)) (BitVec.ofNat 64 0) = false := by
    rw [andW, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  have zax : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0) = decide (reg r.data .rax = 0) := by rw [andW, eqW]; rfl
  let g2 := ghosts m0 openFrame [reg r.data .rax, p, BitVec.ofNat 64 (claimAt a i).lowPoint.length, BitVec.ofNat 64 (claimAt a i).offset, a.stackVec, BitVec.ofNat 64 a.μ]
  have hrs2 : tM.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, hal, -, B2⟩
  · refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) wM hrs2 trivial .nil hpc2 rfl ⟨rfl, r14, r12, rbp, r15, trivial⟩ ⟨word_in (n := 16) (B2.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), trivial⟩
      trivial trivial trivial trivial ⟨rfl, trivial, trivial, trivial⟩ (.refl _) ⟨fun z2 hl2 hz2 _ ↦ .done _ (.inl (hstop z2 hz2 (.inl ⟨hl2.2.2.1, ?_⟩))), fun z2 hl2 _ _ ↦ ?_, fun z2 hl2 _ _ ↦ ?_, trivial⟩
    · rw [go_reg hl2 .rdi (.lit 8) (by decide +kernel) rfl]; show BitVec.ofNat 64 8 ≠ 0; decide
    · exact absurd h0 (of_decide_eq_false (zax.symm.trans hl2.2.1.2.1))
    · exact absurd h0 (of_decide_eq_false (zax.symm.trans hl2.2.1.2.1))
  · refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wM hrs2 trivial .nil hpc2 rfl ⟨rfl, r14, r12, rbp, r15, trivial⟩ ⟨word_in (n := 16) (B2.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), trivial⟩
      trivial trivial trivial trivial ⟨rfl, trivial, trivial, trivial⟩ hr2 ⟨fun z2 hl2 _ _ ↦ absurd (of_decide_eq_true (zax.symm.trans hl2.2.1.1)) h0, fun z2 hl2 hz2 hK2 ↦ ?_, fun z2 hl2 _ _ ↦ ?_, trivial⟩
    · have B3 := B2.leaf (more' := loopWords a pw) hK2 (fun _ hb ↦ (nomatch hb)) [(0, 88, 96)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ h)
      obtain ⟨-, k2, -⟩ := hK2 (o := 8) (f' := openFrame) [(0, 88, 96)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
      have B4 := (B3.add (k2.word (by decide) (by decide) w128')).add (k2.word (by decide) (by decide) w32')
      have h1 : AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) i (reg r.data .rax) p 0 z2.data :=
        ⟨B4, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), go_reg hl2 .rax (.bin .add .W64 (.var 18) (.lit 2)) (by decide +kernel) (addW _ _), go_reg hl2 .rcx (.lit 0) (by decide +kernel) rfl, go_reg hl2 .rdi (.ptr 0 654) (by decide +kernel) (Blocks.ofr_ptr 646),
          go_reg hl2 .r12 (.var 20) (by decide +kernel) rfl, go_reg hl2 .rbp (.var 21) (by decide +kernel) rfl, fun _ ↦ go_reg hl2 .r14 (.var 19) (by decide +kernel) (by rw [Nat.mul_zero, off_zero]; rfl), go_reg hl2 .rbx (.var 18) (by decide +kernel) rfl,
          go_reg hl2 .r15 (.var 22) (by decide +kernel) rfl⟩
      -- The factors one after the other.
      have loop : ∀ n j, a.μ - j = n → j < a.μ → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 2636) → AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) i (reg r.data .rax) p j y.data →
          Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2644) ∧ AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) i (reg r.data .rax) p a.μ z.data) y := fun n ↦ by
        induction n with
        | zero => exact fun j h1 h2 ↦ absurd h1 (by omega)
        | succ n ih =>
          intro j h1 h2 y hy hpy h
          refine (factor_step E h2 hp hoff hle h hpy hy).bind fun z ⟨hz, hx, h'⟩ ↦ ?_
          rcases hx with ⟨hpz, he⟩ | ⟨hpz, hlt⟩
          · exact .done _ ⟨hz, hpz, he ▸ h'⟩
          · exact ih (j + 1) (by omega) hlt z hz hpz h'
      refine (loop _ 0 rfl (by omega) z2 hz2 hl2.2.2 h1).mono fun z ⟨hz, hpz, h⟩ ↦ .inr ⟨hz, hpz, σ2, _, h.built, fun j hj ↦ h.facs j hj (by rw [facs_length] at hj; exact hj), ?_, h.rbx, h.r15⟩
      exact hal 3 (by decide) (by omega)
    · have hc := hl2.2.1.1
      have : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 a.μ)) (BitVec.ofNat 64 0)) = false := hc
      rw [z23] at this
      exact absurd this (by decide)

end

#guard_axioms claim_data
#guard_axioms factor_step
#guard_axioms factors_all

end ProverAsm.Whir.Open.Claims
