module

public import ProverAsm.Whir.Rec.Zero.EntryShare
import all ProverAsm.Whir.Rec.Zero.EntryWalks
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Heavy

/-!
# The recursive prover's entry: the tasks (x86-64)

`enter_tasks`: from directive 167 to 195. The share is rounded up to a power of two, and the blocks of a lane are cut into tasks: word 752 has the blocks of a task, word 288 and R13 the tasks of a lane.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges that the fourth part writes. -/
def limP : List (Nat × Nat × Nat) := [(0, 296, 304), (0, 760, 768)]

/-- The blocks of a task and the tasks of a lane, for `T` threads. -/
def perA (T : Nat) (a : RecArgs) : Nat := perOf T a.nLanes a.B.terms.nBlocks
def partsA (T : Nat) (a : RecArgs) : Nat := partsOf (perA T a) a.B.terms.nBlocks

/-- **Directive 195**, `m1` the state at directive 58, for `T` threads. -/
structure At195 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 m1 m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem (own0 a m0) recFrame σ sc.lines (own0 a m0) (frOf limB ++ frOf limC ++ frOf limP) m
  words : Ws m0 (words115 a m0 ++ words167 a ++ [(288, partsA T a), (752, perA T a)]) m
  few : 0 < partsA T a ∧ partsA T a < 2 ^ 15
  r13 : reg m .r13 = BitVec.ofNat 64 (partsA T a)
  rsi : reg m .rsi = BitVec.ofNat 64 a.stack.length
  rdx : reg m .rdx = BitVec.ofNat 64 384307168202282326
  keep : ∀ r ∈ [Reg64.r12, .r14, .rbp], reg m r = reg m1 r

end

public section

theorem blocks_eq {a : RecArgs} (hN : Nums a) : a.B.terms.nBlocks = 2 ^ (a.μ - 6 - 10) := by
  show 2 ^ (a.B.terms.laneVars - a.B.terms.lowVars) = _
  rw [hN.laneVars, hN.lowVars]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop}

theorem enter_tasks (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a)
    (h : At167 rt S σ T pool wp tb cell sc a m0 m1 st.data) (hpc : st.pc = Host.addrOf (k + 167)) (hr : Reaches s0 st)
    (cont : ∀ st', At195 rt S σ T pool wp tb cell sc a m0 m1 st'.data → st'.pc = Host.addrOf (k + 195) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hN := nums hE hB
  have hk := h.mid.kept
  obtain ⟨hl1, hl2⟩ := hN.lanes
  have hT : T < 2 ^ 56 := hE.few.2.2
  have hT1 : 1 ≤ T := by
    obtain ⟨⟨_, _, -, -, -, -, hT1⟩, -, -⟩ := topo_readOk H hAr hk
    exact hT1
  have hj : a.μ - 6 - 10 < 15 := by have := hN.mu; omega
  -- The share, rounded up.
  obtain ⟨n, hn⟩ : ∃ n, n = (8 * T + a.nLanes - 1) / a.nLanes := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hn2 : n < 2 ^ 60 := by rw [hn]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  obtain ⟨e, he, hne⟩ := npo_pow hn1 hn2
  have hper : perA T a = perE e (a.μ - 6 - 10) := by
    show max (_ / ((8 * T + max a.nLanes 1 - 1) / max a.nLanes 1).nextPowerOfTwo) _ = _
    rw [Nat.max_eq_left hl1, ← hn, hne, blocks_eq hN]
    rfl
  have hparts : partsA T a = partsOf (perE e (a.μ - 6 - 10)) (2 ^ (a.μ - 6 - 10)) := by
    show partsOf (perA T a) _ = _
    rw [hper, blocks_eq hN]
  obtain ⟨-, -, b1, b2, b3, b4⟩ := tasks_num e he _ hj
  rw [← hparts] at b3 b4
  rw [← hper] at b1 b2
  have hpow : 2 ^ (a.μ - 6 - 10) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : (2 : Nat) ^ 14 = 16384 := rfl
  have hE0 : ∀ (m : MachineData), Extra S m0 m [] := fun _ ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (8 * T / a.nLanes), BitVec.ofNat 64 (8 * T % a.nLanes)]
  have hA : WideAt m0 recFrame [] atD g := rfl
  refine seg_walk H hS hp hk wD hA (hE0 _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.rax)
    · exact .inr (.inr h.rdx)
  obtain ⟨M1, -, rg, -⟩ := seg_leaf H hAr hS hk hA (hE0 _) (fun _ h ↦ h) hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
  have hax : reg s1.data .rax = BitVec.ofNat 64 (2 ^ e) := (rg .rax rfl).trans (by
    show (if (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (8 * T / a.nLanes)) (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (8 * T % a.nLanes)) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 2)) = true then
      BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (UnOp.apply .clz .W64 (BinOp.apply .add .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (8 * T / a.nLanes)) (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (8 * T % a.nLanes)) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 18446744073709551615)))) (BitVec.ofNat 64 1) else BitVec.ofNat 64 1) = _
    have hq : 8 * T / a.nLanes + 1 < 2 ^ 64 := by have := Nat.div_le_self (8 * T) a.nLanes; omega
    have hm : 8 * T % a.nLanes < 2 ^ 64 := by have := Nat.mod_lt (8 * T) (y := a.nLanes) (by omega); omega
    rw [ceil_num hq hm, ceil_eq (by omega), ← hn, npo_num hn1 hn2, hne])
  have hk1 := M1.kept
  have W1 : Ws m0 (words115 a m0 ++ words167 a) s1.data := fun x hx ↦ M1.word (h.words x hx) rfl (by
    rcases List.mem_append.mp hx with hx | hx
    · exact (words115_ok a m0 (L := []) rfl rfl x hx).2
    · simp only [words167, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
  let g2 := gv s1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (2 ^ e), BitVec.ofNat 64 (2 ^ (a.μ - 6 - 10)), BitVec.ofNat 64 (a.μ - 6 - 10)]
  have hA2 : WideAt m0 recFrame [] atP g2 := rfl
  obtain ⟨v1, v2⟩ := tasks_eval (env := atP.envAt k g2 s1.data) he hj rfl rfl rfl
  rw [← hper] at v1
  rw [← hparts] at v2
  refine seg_walk H hS hp hk1 wP hA2 (hE0 _) hl.2.2 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr1 ⟨fun s2 hl2 _ ↦ ?_, fun s2 hl2 hr2 ↦ ?_, trivial⟩
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr hax)
    · exact .inr (.inr ((rg .r13 rfl).trans h.r13))
    · exact .inr (.inr ((rg .rbx rfl).trans h.rbx))
  · exfalso
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ e)) (BitVec.ofNat 64 (2 ^ e))) (BitVec.ofNat 64 0) = true := hl2.2.1.1
    have h3 : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h4 := Nat.two_pow_pos e
    rw [and_self64, eq_nat h3 (by decide), decide_eq_true_eq] at h2
    omega
  · obtain ⟨M2, rw2, rg2, -⟩ := seg_leaf H hAr hS hk1 hA2 (hE0 _) (fun _ h ↦ h) hl2 (f' := recFrame) (o := 8) rfl (by omega) (lim := limP) (by decide +kernel) fun p hp' ↦ .inl ((show ∀ p ∈ limP, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame by decide) p hp')
    refine cont s2 ⟨?_, fun x hx ↦ ?_, ⟨b4, by omega⟩, (rg2 .r13 (v := partsS) rfl).trans v2, (rg2 .rsi rfl).trans ((rg .rsi rfl).trans h.rsi), rg2 .rdx rfl, fun r hr ↦ Eq.trans ?_ (h.keep r hr)⟩ hl2.2.2 hr2
    · have := (h.mid.trans_keep M1).trans_keep M2
      rwa [show frOf [] = [] from rfl, List.append_nil] at this
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx' | hx'
        · obtain ⟨h9, h10⟩ := words115_ok a m0 (L := frOf limP) (by decide) (by decide) x hx'
          exact M2.word (W1 x hx) h9 h10
        · have h9 : clear (frOf limP) x.1 = true ∧ x.1 + 8 ≤ frN := by
            simp only [words167, List.mem_cons, List.not_mem_nil, or_false] at hx'
            rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by rfl, Nat.le_of_ble_eq_true rfl⟩
          exact M2.word (W1 x hx) h9.1 h9.2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · have := rw2 (o := 288) (v := partsS) (by decide +kernel)
          rwa [v2, nat64 (by omega)] at this
        · have := rw2 (o := 752) (v := perS) (by decide +kernel)
          rwa [v1, nat64 (by omega)] at this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [(rg2 .r12 rfl).trans (rg .r12 rfl), (rg2 .r14 rfl).trans (rg .r14 rfl), (rg2 .rbp rfl).trans (rg .rbp rfl)]

end

#guard_axioms enter_tasks

end

end ProverAsm.Whir.Rec.Zero
