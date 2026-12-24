module

public import ProverAsm.Bus.X64.Products.Q.Calls
public import ProverAsm.Bus.X64.Products.Q.Kit

/-!
# `gkr::prove_products_with`: `Q`'s call leaves of the allocator

`q_mallocQ`: a walk's leaf at `malloc`'s call from a cut `A` between two dispatches to `B` of `Bs`
reaches `QR`: `q_malloc` (from `QPl` at phase `0`, `QPl.now`), its `hlim` from a decided check (the
cut's dirty ranges and the leaf's the stack's or `IN_TASK`'s byte, in `B`'s dirty ranges), the rest
bundled as `MallocRest`.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **What `q_mallocQ` still takes at a call site** besides the walk's decided checks: the stack the
callee uses (`Sr`) and `malloc`'s contract there, the size positive (`MallocSpec`'s pre), the regions
from 25 on off the call's footprint,
`A`'s own facts across the leaf, the ghosts `PQG` kept and, after the call (`Allocated` with
`malloc`'s alignment), `B`'s new regions, aliases and bounds and its own facts. -/
def MallocRest (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (sc : Scratches) (a : ProductsArgs) (Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop)
    (A B : Cut2) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (p : Nat)
    (g : Nat → BitVec 64) (st st1 : MachineState) : Prop :=
  ∃ Sr : Nat, Sr + 3200 ≤ S ∧ MallocSpec rt Sr ∧ 0 < (reg st1.data .rdi).toNat ∧
    (∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) ∧
    (∀ σr, Xc A σr g st.data → Xc A σr g st1.data) ∧
    (∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j) ∧
    ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → Xc A σr g st1.data →
      ∀ (st2 : MachineState) (σ' : RtState),
        Allocated rt Sr σr σ' st1.data st2.data (reg st2.data .rax) (reg st1.data .rdi).toNat
          (MallocAligned (reg st1.data .rdi).toNat) → st2.data.df = false →
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        (RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          Xc B σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)

/-- **`malloc(n)`'s call leaf** of a walk of `Q` from a cut `A` between two dispatches (`qPhase` `0`
at `A` and at `B`) to `B` of `Bs`: `q_malloc`, the cut's dirty ranges and the leaf's the stack's or
`IN_TASK`'s byte (in `B`'s dirty ranges, `hd`), the rest `MallocRest`. -/
theorem q_mallocQ (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {Bs : List Cut2} (hB : B ∈ Bs)
    (hAs : Std A) (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r)
    (hphA : qPhase A.i = 0) (hphB : qPhase B.i = 0)
    (hA24 : A.rs[24]? = some (taskG, 1)) (hB24 : B.rs[24]? = some (taskG, 1))
    (hBd : B.dirty.contains (24, 0, 1) = true)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) A g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim [] [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hd : (A.dirty.tail ++ (lim ++ [])).all (fun q => StackLim q || q == (24, 0, 1)) = true)
    (hR : MallocRest k rt S σ0 m0 T sc a Xc A B σ res resM p g st st1) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st1 := by
  obtain ⟨Sr, hSr, hmal, hrdi0, hown, hXl, hg, hpost⟩ := hR
  have hA' : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) g d) g st :=
    { hA with p := ⟨hA.p.1, hA.p.2.pl fun _ _ h => (QPl.now hphA).mp h⟩ }
  have hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ []), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x := fun q hq => by
    have h := List.all_eq_true.mp hd q hq
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | rfl
    · exact .inl h
    · exact .inr fun x hx st2 => .inl (R.task_dirty (R.regions_some hA24) (R.regions_some hB24)
        (List.contains_iff_mem.mp hBd) (hg st2 taskG (.inr (.inl rfl))) hx)
  refine (q_malloc hpre hS hSr hmal hAs hBs hAborn (R.regions_some hA24) hA' hm hrsp hpc hrdi0 hok hkeys hres hlimS
    hlim hown hXl hg hpost).mono fun st2 h => ?_
  exact .inr ⟨B, hB, _, { h with p := ⟨h.p.1, h.p.2.pl fun _ _ hp => (QPl.now hphB).mpr hp⟩ }⟩

end

end

end ProverAsm.Bus.X64.Products.Q
