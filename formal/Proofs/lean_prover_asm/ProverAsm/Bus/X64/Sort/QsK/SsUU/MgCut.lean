module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Leaf
public import ProverAsm.Bus.X64.Sort.QsK.SsIns

/-!
# `quicksort<(usize, usize)>`'s small sort: into the merge's cuts

`into_mg`, `into_od`: a leaf of the frame's top to the merge's loop (`mg`) and to its end (`od`), their facts
`QsK.SsF`'s. Their regions: the runs' fronts and backs in the scratch's area, read only, and the output's ends in `cur`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **Into the merge's loop.** -/
theorem into_mg (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σOf mg Sy) A mg 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : SsF.PMg LexLe keyUU rt S σ xs m0 σc pre cur (gOf (σOf mg Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 9) (fact rt S σ xs m0 9) (gOf (σOf mg Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf mg Sy) (A.envAt k g st.data) with hg'
  have hP' := hP
  obtain ⟨hb, ⟨-, -, h33⟩, h2, W, kk, a, b, p, q, V, -, hkh, ⟨ha, hpp, hbb, hq, -⟩, g36, g35, g39, g38, g37, g40,
    -⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have n36 := el_sp_nat hpre hS (j := a) (by omega)
  have n35 := el_sp_nat hpre hS (j := hl cur + b) (by omega)
  have n39 := el_sp_nat hpre hS (j := p) (by omega)
  have n38 := el_sp_nat hpre hS (j := hl cur + q) (by omega)
  have t39 := pred16_nat g39 (by omega)
  have t38 := pred16_nat g38 (by omega)
  have n37 := el_v_nat hpre hb.2.2.2.1 (i := kk) (by omega)
  have n40 := el_v_nat hpre hb.2.2.2.1 (i := cur.length - 1 - kk) (by omega)
  rw [← g36] at n36
  rw [← g35] at n35
  rw [← g37] at n37
  rw [← g40] at n40
  rw [n39] at t39
  rw [n38] at t38
  have hreg : (node 9).regions g' = [(g' 17, 56), (g' 36, 16), (g' 35, 16), (g' 39, 16), (g' 38, 16), (g' 37, 16),
      (g' 40, 16)] := rfl
  -- each region: in the scratch's area (`1` to `4`) or `cur`'s output ends (`5`, `6`)
  have loc : ∀ r b n, 1 ≤ r → ((node 9).regions g')[r]? = some (b, n) → n = 16 ∧
      ((r ≤ 4 ∧ (rspOf m0).toNat - 840 ≤ b.toNat ∧ b.toNat + 16 ≤ (rspOf m0).toNat - 48) ∨
        (r = 5 ∧ b.toNat = (reg m0 .rdi).toNat + 16 * (pre.length + kk)) ∨
        (r = 6 ∧ b.toNat = (reg m0 .rdi).toNat + 16 * (pre.length + (cur.length - 1 - kk)))) := by
    intro r b n hr h
    rw [hreg] at h
    clear_value g'
    clear hP hreg hA hm hok hAp hpc n39 n38 g36 g35 g37 g40 g38 g39 hpre hb
    rcases r with _ | _ | _ | _ | _ | _ | _ | r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
        List.getElem?_nil, reduceCtorEq] at h
    · omega
    all_goals obtain ⟨rfl, rfl⟩ := h
    · exact ⟨rfl, .inl ⟨by decide, by omega, by omega⟩⟩
    · exact ⟨rfl, .inl ⟨by decide, by omega, by omega⟩⟩
    · exact ⟨rfl, .inl ⟨by decide, by omega, by omega⟩⟩
    · exact ⟨rfl, .inl ⟨by decide, by omega, by omega⟩⟩
    · exact ⟨rfl, .inr (.inl ⟨rfl, n37⟩)⟩
    · exact ⟨rfl, .inr (.inr ⟨rfl, n40⟩)⟩
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 9).rs.length = 7 := rfl
      simp only [node, mg, List.mem_cons, List.not_mem_nil, or_false]; omega) rfl
    (fun r hr b n hb' => by
      obtain ⟨rfl, h⟩ := loc r b n hr hb'
      refine ⟨by decide, ?_⟩
      rcases h with ⟨-, h1, h2⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨by omega, by omega⟩
      · exact .inl ⟨by omega, by omega⟩)
    (fun r r2 b n b2 n2 h1 h2 hne hb1 hb2 hro => by
      obtain ⟨rfl, l1⟩ := loc r b n h1 hb1
      obtain ⟨rfl, l2⟩ := loc r2 b2 n2 h2 hb2
      rw [show (node 9).ro = [1, 2, 3, 4] from rfl] at hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
      unfold Apart
      rcases l1 with ⟨l1, l1a, l1b⟩ | ⟨rfl, l1⟩ | ⟨rfl, l1⟩ <;>
        rcases l2 with ⟨l2, l2a, l2b⟩ | ⟨rfl, l2⟩ | ⟨rfl, l2⟩ <;> omega) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, mg, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [ofInt0]; exact (Env.base_eq (by rw [reg_at]; rfl)).symm)

/-- **Into the merge's end.** -/
theorem into_od (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + od.i))
    (hok : edgeOk2 (σOf od Sy) A od 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : SsF.POd LexLe keyUU rt S σ xs m0 σc pre cur (gOf (σOf od Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 10) (fact rt S σ xs m0 10) (gOf (σOf od Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf od Sy) (A.envAt k g st.data) with hg'
  have hP' := hP
  obtain ⟨hb, ⟨-, -, h33⟩, h2, W, a, b, p, q, V, -, ⟨ha, -, hbb, -⟩, g36, g35, -, -, g37⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have n36 := el_sp_nat hpre hS (j := a) (by omega)
  have n35 := el_sp_nat hpre hS (j := hl cur + b) (by omega)
  have n37 := el_v_nat hpre hb.2.2.2.1 (i := hl cur) (by omega)
  rw [← g36] at n36
  rw [← g35] at n35
  rw [← g37] at n37
  have hreg : (node 10).regions g' = [(g' 17, 56), (g' 36, 16), (g' 35, 16), (g' 37, 16)] := rfl
  have loc : ∀ r b n, 1 ≤ r → ((node 10).regions g')[r]? = some (b, n) → n = 16 ∧
      ((r ≤ 2 ∧ (rspOf m0).toNat - 840 ≤ b.toNat ∧ b.toNat + 16 ≤ (rspOf m0).toNat - 48) ∨
        (r = 3 ∧ b.toNat = (reg m0 .rdi).toNat + 16 * (pre.length + hl cur))) := by
    intro r b n hr h
    rw [hreg] at h
    clear_value g'
    clear hP hreg hA hm hok hAp hpc g36 g35 g37 hpre hb
    rcases r with _ | _ | _ | _ | r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
        List.getElem?_nil, reduceCtorEq] at h
    · omega
    all_goals obtain ⟨rfl, rfl⟩ := h
    · exact ⟨rfl, .inl ⟨by decide, by omega, by omega⟩⟩
    · exact ⟨rfl, .inl ⟨by decide, by omega, by omega⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, n37⟩⟩
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 10).rs.length = 4 := rfl
      simp only [node, od, List.mem_cons, List.not_mem_nil, or_false]; omega) rfl
    (fun r hr b n hb' => by
      obtain ⟨rfl, h⟩ := loc r b n hr hb'
      refine ⟨by decide, ?_⟩
      rcases h with ⟨-, h1, h2⟩ | ⟨-, h⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨by omega, by omega⟩)
    (fun r r2 b n b2 n2 h1 h2 hne hb1 hb2 hro => by
      obtain ⟨rfl, l1⟩ := loc r b n h1 hb1
      obtain ⟨rfl, l2⟩ := loc r2 b2 n2 h2 hb2
      rw [show (node 10).ro = [1, 2] from rfl] at hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
      unfold Apart
      rcases l1 with ⟨l1, l1a, l1b⟩ | ⟨rfl, l1⟩ <;>
        rcases l2 with ⟨l2, l2a, l2b⟩ | ⟨rfl, l2⟩ <;> omega) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, od, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    (rw [ofInt0]; exact (Env.base_eq (by rw [reg_at]; rfl)).symm)

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
