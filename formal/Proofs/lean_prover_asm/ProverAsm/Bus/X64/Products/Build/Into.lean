module

public import ProverAsm.Bus.X64.Products.Build.Start
public import ProverAsm.Bus.X64.Products.Build.Model
import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Call
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A tree's levels: the one call of `products_into`

`into_call`: a level of fewer than 8192 scalars has its full rows' products computed by one call, into the block for the next level.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {R : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {q cp : BitVec 64} {nq nc : Nat} {cur : List E} {L : List (Nat × Nat)}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **The precondition of `products_into`** for a level at `cp` and a block at `q`. -/
theorem into_pre (X : Cx') (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (taken g) (g.regions m0) m0 σ' lines own st.data) (hq : (q, nq) ∈ own) (hc : (cp, nc) ∈ own) (hne : (cp, nc) ≠ (q, nq)) (lq : 24 * (cur.length / 4) ≤ nq)
    (lc : 24 * cur.length ≤ nc) (hP : EsAt st.data.dmem cp cur) (rdi : reg st.data .rdi = cp) (rsi : (reg st.data .rsi).toNat = cur.length) (rdx : reg st.data .rdx = q) (rcx : (reg st.data .rcx).toNat = cur.length / 4)
    (hrt : RtPre rt Sr σ' st.data) (hcr : CallRule st.data) : ProductsIntoPre rt Sr cur st.data := by
  have H := X.home
  have hroom := X.room
  have hst := stack_wrap H h.rsp hroom
  have Rt := X.ro.sub (ts' := tableRegions productsRodata) fun _ h ↦ List.mem_append_right _ h
  have hT : TablesAt m0 S productsRodata := X.call.pre.2.2.2.2.2.2.2.2.2.1.1
  have l1 := own_live h hq
  have l2 := own_live h hc
  simp only at l1 l2
  have stk : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ scratchRet st.data Sr q := fun b hb q hq' hx ↦ h.own_stk H hb hq' (stk_ret H (h.callee_ret H (by omega) (by have := H.depth; omega) hx))
  have a1 : Apart q nq (rspOf st.data - BitVec.ofNat 64 Sr) (Sr + 8) := Fragment.apart_of_disjoint l1.2.2.2.2.1 (by omega) l1.2.1 hst fun x h1 h2 ↦ stk _ hq x h1 h2
  have a2 : Apart cp nc (rspOf st.data - BitVec.ofNat 64 Sr) (Sr + 8) := Fragment.apart_of_disjoint l2.2.2.2.2.1 (by omega) l2.2.1 hst fun x h1 h2 ↦ stk _ hc x h1 h2
  have a3 := own_apart h hc hq hne
  have gq := (hrt.gotAt (syms := ["memcpy"]) (areas := [(cp, nc), (q, nq)]) (by decide +kernel) fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨l2.2.1, l2.2.2.2.2.1, fun l hl i hi hx ↦ h.run.1.2.2.2.1 _ (h.own.live _ hc) l hl i hi hx⟩
    · exact ⟨l1.2.1, l1.2.2.2.2.1, fun l hl i hi hx ↦ h.run.1.2.2.2.1 _ (h.own.live _ hq) l hl i hi hx⟩).1
  rw [ProductsIntoPre, rdi, rdx]
  refine ⟨⟨hcr, Runtime.DataOk.of_inv hrt.2.1 fun x hx hy ↦ ?_⟩, hrt.1, ⟨fun t ht ↦ Rt.tablesAt H h (by omega) (by have := H.depth; omega) hT t (NextLevelTramp.productsInto_sub t ht), fun x hx hy ↦ ?_⟩, rsi, hP, rcx, fun i hi ↦ l1.1 i (by omega), ⟨by unfold NoWrap; omega, ?_⟩,
    ⟨by unfold NoWrap; omega, ?_⟩, ?_, ⟨fun l hl ↦ ?_, gq.2⟩, by omega⟩
  · rcases hx with hx | hx
    · exact hrt.2.2.2.1 x hx hy
    · exact (live_byte h.la (h.own.live _ hq) (Nat.lt_of_lt_of_le hx lq)).2 hy
  · obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have hr : InRegions (tableRegions productsRodata) x := ⟨_, List.mem_map.mpr ⟨t', NextLevelTramp.productsInto_sub t' ht', rfl⟩, hx⟩
    obtain ⟨r, hr', hy⟩ := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ro_own h Rt hc hr (Nat.lt_of_lt_of_le hy lc)
    · exact ro_own h Rt hq hr (Nat.lt_of_lt_of_le hy lq)
  · unfold Apart at a2 ⊢; omega
  · unfold Apart at a1 ⊢; omega
  · unfold Apart at a3 ⊢; simp only at a3; omega
  · obtain ⟨b1, b2, b3, b4⟩ := gq.1 l hl
    refine ⟨b1, b2, b3, fun a ha ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · have := b4 _ (.head _); unfold Apart at this ⊢; simp only at this ⊢; omega
    · have := b4 _ (.tail _ (.head _)); unfold Apart at this ⊢; simp only at this ⊢; omega

/-- **The call.** -/
theorem into_call (X : Cx') (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre rt Sr cur) (ProductsIntoPost Sr cur)) (P : Hold' L hold d0 lines (depth m0 + 8) own σ' st.data) (hpc : st.pc = Kraken.label! productsIntoLabel)
    (hq : (q, nq) ∈ own) (hn : (q, nq) ∉ hold) (hc : (cp, nc) ∈ own) (hne : (cp, nc) ≠ (q, nq)) (lq : 24 * (cur.length / 4) ≤ nq)
    (lc : 24 * cur.length ≤ nc) (hP : EsAt st.data.dmem cp cur) (rdi : reg st.data .rdi = cp) (rsi : (reg st.data .rsi).toNat = cur.length) (rdx : reg st.data .rdx = q) (rcx : (reg st.data .rcx).toNat = cur.length / 4) (hs : Reaches s0 st)
    (cont : ∀ st', Hold' L hold d0 lines (depth m0) own σ' st'.data → EsAt st'.data.dmem q (rowsOf cur) → After m0 (Kit.written g m0) s0 st productsIntoLabel [] (own.filter (· ≠ (q, nq))) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine Hold.pure (l := productsIntoLabel) X.home (hpi cur) X.room P hpc (fun h1 h2 ↦ into_pre X P.kept hq hc hne lq lc hP rdi rsi rdx rcx h1 h2) hs (X := InRange q (24 * (cur.length / 4))) hq hn (fun x hx ↦ Nat.lt_of_lt_of_le hx lq)
    (fun m' ⟨e1, _, _, _, e5, e6⟩ ↦ ⟨e6, fun x hx ↦ e5 x fun hy ↦ hx (by rw [rdx] at hy; exact hy.symm), e1⟩) fun st' hQ P' ha ↦ cont st' P' ?_ ha
  have := hQ.2.2.2.1
  rw [rdx] at this
  rw [rowsOf_eq]
  exact this

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.into_call
