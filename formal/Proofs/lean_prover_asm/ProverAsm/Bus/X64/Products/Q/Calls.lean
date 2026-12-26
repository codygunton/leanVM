module

public import ProverAsm.Bus.X64.Products.Q.Step
public import ProverAsm.Bus.X64.Products.R.Reserve
public import ProverAsm.Bus.X64.Products.RL.Step

/-!
# `gkr::prove_products_with`: `Q`'s calls of the allocator

`q_rtcall` with the callee's contract instantiated:

- `loc_not_callee`: a byte of the local area is off a callee's stack and return address, the callee
  entered from the local area's base;
- `q_memalign`: `posix_memalign(out, align, n)` with `out` a slot of the local area in the leaf's call
  ranges (`lo8`'s block, the slots' block): the bytes it writes are `out`'s, which it does not give
  the runtime (`NoGift`); the block it hands out is memory a call may change (`handed_from`);
- `q_malloc`: `malloc(n)` (`coarsen`'s blocks, the round point's): it is given nothing;
- `q_coarsen`: `coarsen(out, runs, len)` into a local slot;
- `q_dispatchS`: a dispatch's call (its contract's `RtStep` from the lines `PQ`'s pool holds), `PQ`
  after it by `PQ.dispatch`.

The site's `Fresh2`, aliases, bounds and own facts `X'` stay hypotheses, given the contract's
postcondition (`PmPost`, `Allocated`).
-/

namespace ProverAsm.Bus.X64.Products.Q

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- `posix_memalign(out, align, n)`'s postcondition (`PosixMemalignSpec`) from `σ` to `σ'`. -/
abbrev PmPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let a := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
  ((reg m' .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
      RtPost rt S σ σ' (InRange out 8) m m' ∧ NoGift σ σ' m ∧ WordAt m'.dmem out 8 q.toNat ∧
      Handed S σ σ' (fun _ ↦ False) m m' q n ∧ q.toNat % a = 0 ∧ σ'.live = (q, n) :: σ.live) ∨
    ((reg m' .rax).setWidth 32 ≠ 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A byte of the local area is off a callee's stack** and return address, the callee entered from
the local area's base `l`. -/
theorem loc_not_callee (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d : MachineData} (hd : rspOf d = l - 8#64)
    {i : Nat} (hi : i < 3072) : ¬scratchRet d Sr (l + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hl
  have h8 : (l - 8#64).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  have hli : (l + BitVec.ofNat 64 i).toNat = l.toNat + i := toNat_add_ofNat _ _ (by omega)
  intro hx
  unfold scratchRet at hx
  rw [hd, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), hli] at hx
  omega

/-- A byte of the local area's ranges `clim` (region 8 only, within its 3072 bytes) is the local
area's. -/
theorem clim_loc {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} {d : MachineData}
    {clim : List (Nat × Nat × Nat)} (h8 : ∀ q ∈ clim, q.1 = 8 ∧ q.2.2 ≤ 3072) {x : BitVec 64}
    (hx : InLim (A.envAt k g d) clim x) : ∃ i < 3072, x = g 24 + BitVec.ofNat 64 i ∧
      (g 24).toNat + i < 2 ^ 64 := by
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
  obtain ⟨e8, hhi⟩ := h8 q hq
  have e : (A.envAt k g d).regions[8]? = some (g 24, 3072) := (hAs.region g (by omega)).trans rfl
  rw [e8, e] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  refine ⟨x.toNat - (g 24).toNat, by omega, ?_, by have := x.isLt; omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := x.isLt; omega)]
  omega

/-- **`posix_memalign(out, align, n)` from a cut of `Q`** (`q_rtcall`), `out` the local area's slot
at offset `o` (RDI), in the leaf's call ranges `clim` (the local area's), `align` (RSI) a power of
two from `8`, `n` (RDX) positive: the bytes the call writes are `out`'s, which it does not give the runtime (`NoGift`);
after it (`hpost`, from `PmPost`) `B`'s new regions, aliases and bounds and `X'`. -/
theorem q_memalign (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {A B : Cut2} (hAs : Std A)
    (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "posix_memalign" B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclim8 : ∀ q ∈ clim, q.1 = 8 ∧ q.2.2 ≤ 3072)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    {o : Nat} (hout : reg st1.data .rdi = g 24 + BitVec.ofNat 64 o)
    (hoc : ∃ q ∈ clim, q.2.1 ≤ o ∧ o + 8 ≤ q.2.2)
    (halign : ∃ j, 3 ≤ j ∧ (reg st1.data .rsi).toNat = 2 ^ j) (hrdx0 : 0 < (reg st1.data .rdx).toNat)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hpost : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data →
      ∀ (st2 : MachineState) (σ' : RtState), PmPost rt Sr σr σ' st1.data st2.data → st2.data.df = false →
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        (RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  have hl := hb.loc
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans hb.df
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hl
  obtain ⟨qo, hqo, hlo, hhi⟩ := hoc
  have ho : o + 8 ≤ 3072 := (Nat.le_trans hhi (hclim8 qo hqo).2)
  have hle : ∀ i, reg st1.data .rdi + BitVec.ofNat 64 i = g 24 + BitVec.ofNat 64 (o + i) :=
    fun i => by rw [hout, addr_add]
  have e8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := (hAs.region g (by omega)).trans rfl
  /- `out`'s bytes: the local area's, in `clim`, none of the runtime's, data memory -/
  have hoA : ∀ i < 8, InLim (A.envAt k g st.data) clim (g 24 + BitVec.ofNat 64 (o + i)) := fun i hi => by
    refine ⟨qo, hqo, g 24, 3072, (hclim8 qo hqo).1 ▸ e8, ?_, ?_⟩ <;>
      rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  have hoS : ∀ i < 8, scratchRet m0 S (g 24 + BitVec.ofNat 64 (o + i)) := fun i hi =>
    R.loc_scratch hpre hS hb (by omega)
  have hoO : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ i < 8,
      ¬σr.own (g 24 + BitVec.ofNat 64 (o + i)) := fun σr hrt i hi h =>
    rtMemT_not_stack hpre (hrt.2.2 _ h) (hoS i hi)
  have hap : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ i < 8,
      ¬RtFoot σr Sr st1.data (g 24 + BitVec.ofNat 64 (o + i)) := fun σr hrt i hi =>
    BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) 8 _ _ e8 (o + i) (by omega)
  refine q_rtcall hpre hS hSr hAs hBs hAborn hAt hA hm hrsp hpc (fun σr => hpm σr) hok hkeys hres hlimS hlim
    (fun x hx => by
      obtain ⟨i, hi, rfl, -⟩ := clim_loc hAs hclim8 hx
      exact R.loc_scratch hpre hS hb hi)
    hown hXl (fun σr hrt _ => ?_) hg fun σr hrt hx1 st2 ⟨⟨σ', hpp⟩, hdf2⟩ => ?_
  · refine ⟨⟨callee_rtPreM hpre hSr hb.loc hr hk0 hrt, halign, fun i hi => ?_, ?_, fun i hi => ⟨?_, ?_⟩,
      fun l hl i hi hin => ?_, hrdx0⟩, hdf1⟩
    · rw [hle]
      cases h : st1.data.dmem.get? (g 24 + BitVec.ofNat 64 (o + i))
      · exact absurd (.inr (.inr (by rw [h]; rfl))) (hap σr hrt i hi)
      · rfl
    · show (reg st1.data .rdi).toNat + 8 ≤ 2 ^ 64
      rw [hout, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hle]; exact hoO σr hrt i hi
    · rw [hle]; exact loc_not_callee hpre hSr hb.loc hr (by omega)
    · obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact (pre_rt hpre).2.2.2.2.2 l hl i hi (by rw [e, hle]; exact hoS j hj)
  · obtain ⟨hfr, hal, hbd, hX'⟩ := hpost σr hrt hx1 st2 σ' hpp.1 hdf2
    rcases hpp.1 with ⟨-, q, hpost', hng, -, hH, -, hlv⟩ | ⟨-, hpost', hlv⟩
    · refine ⟨σ', InRange (reg st1.data .rdi) 8, hpost', fun b hb => by rw [hlv]; exact List.mem_cons_of_mem _ hb,
        fun x hx => ?_, fun x hx ho => ?_, fun b hb => ?_, hdf2, hfr, hal, hbd, hX'⟩
      · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
        rw [hle]; exact hoA j hj
      · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
        rw [hle] at ho
        rcases hng _ ho with h | h
        · exact hoO σr hrt j hj h
        · exact hap σr hrt j hj (.inr (.inr h))
      · rw [hlv] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr fun _ hx => handed_from hrt hk0 hH (fun _ h => h.elim) hx
        · exact .inl hb
    · exact ⟨σ', fun _ => False, hpost', fun b hb => hlv ▸ hb, fun _ h => h.elim, fun _ h => h.elim,
        fun b hb => .inl (hlv ▸ hb), hdf2, hfr, hal, hbd, hX'⟩

/-- **`coarsen(out, runs, len)` from a cut of `Q`** (`q_rtcallS`), `out` the local area's slot at
offset `o` (RDI, 24 bytes), in the leaf's call ranges `clim`: the bytes the call writes are `out`'s,
which it does not give the runtime (`NoGift`); the result's block, if any, is memory a call may change
(`handed_from`), the live blocks after it `CoarsenPost`'s (`Allocated`'s form). The precondition
(`hPc`) and, after the call, `B`'s new regions, aliases and bounds and `X'` given. -/
theorem q_coarsen (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hco : ProverAsm.Contract.Bus.Balance.CoarsenSpec rt Sr)
    {A B : Cut2} (hAs : Std A)
    (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverAsm.Contract.Bus.Balance.coarsenLabel B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclim8 : ∀ q ∈ clim, q.1 = 8 ∧ q.2.2 ≤ 3072)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    {o : Nat} (hout : reg st1.data .rdi = g 24 + BitVec.ofNat 64 o)
    (hoc : ∃ q ∈ clim, q.2.1 ≤ o ∧ o + 24 ≤ q.2.2) {ones : List (Nat × Nat)}
    (hPc : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data →
      ProverAsm.Contract.Bus.Balance.CoarsenPre rt Sr σr ones st1.data)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hpost : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data →
      ∀ (st2 : MachineState),
        ProverAsm.Contract.Bus.Balance.CoarsenPost rt Sr σr ones st1.data st2.data →
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        ∀ σ', RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hb := hA.p.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hb.loc
  obtain ⟨qo, hqo, hlo, hhi⟩ := hoc
  have ho : o + 24 ≤ 3072 := Nat.le_trans hhi (hclim8 qo hqo).2
  have hle : ∀ i, reg st1.data .rdi + BitVec.ofNat 64 i = g 24 + BitVec.ofNat 64 (o + i) :=
    fun i => by rw [hout, addr_add]
  have e8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := (hAs.region g (by omega)).trans rfl
  have hoA : ∀ i < 24, InLim (A.envAt k g st.data) clim (g 24 + BitVec.ofNat 64 (o + i)) := fun i hi => by
    refine ⟨qo, hqo, g 24, 3072, (hclim8 qo hqo).1 ▸ e8, ?_, ?_⟩ <;>
      rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  have hoO : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ i < 24,
      ¬σr.own (g 24 + BitVec.ofNat 64 (o + i)) := fun σr hrt i hi h =>
    rtMemT_not_stack hpre (hrt.2.2 _ h) (R.loc_scratch hpre hS hb (by omega))
  have hap : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ i < 24,
      ¬RtFoot σr Sr st1.data (g 24 + BitVec.ofNat 64 (o + i)) := fun σr hrt i hi =>
    BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) 8 _ _ e8 (o + i) (by omega)
  refine q_rtcallS hpre hS hSr hAs hBs hAborn hAt hA hm hrsp hpc (fun σr => hco σr ones) hok hkeys hres hlimS
    hlim (fun x hx => by
      obtain ⟨i, hi, rfl, -⟩ := clim_loc hAs hclim8 hx
      exact R.loc_scratch hpre hS hb hi)
    hown hXl (fun σr hrt hx1 => hPc σr hrt hx1) hg fun σr hrt hx1 st2 hq => ?_
  obtain ⟨hfr, hal, hbd, hX'⟩ := hpost σr hrt hx1 st2 hq
  obtain ⟨σ', p', cap, hdf2, hpost', hng, hkl, -, -, -, -, hcl⟩ := id hq
  refine ⟨σ', InRange (reg st1.data .rdi) 24, hpost', hkl, fun x hx => ?_, fun x hx ho => ?_,
    fun b hb => ?_, hdf2, hfr, hal, hbd, hX' σ'⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rw [hle]; exact hoA j hj
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rw [hle] at ho
    rcases hng _ ho with h | h
    · exact hoO σr hrt j hj h
    · exact hap σr hrt j hj (.inr (.inr h))
  · rcases hcl with ⟨-, hl⟩ | ⟨-, hH, hl⟩
    · exact .inl (hl ▸ hb)
    · rw [hl] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr fun _ hx => handed_from hrt hk0 hH (fun _ h => h.elim) hx
      · exact .inl hb

/-- **The runs' `Vec` `coarsen` returns is a live `RL.Blk`** (`RL.VecLive`, 16 bytes a run), its
capacity `cap` and pointer `p` as `CoarsenPost` states them: none for `cap = 0`, else the block it
handed out (`Blk.handed`), live after it; the runtime at `σr` along the dispatches keeping the
entry's live blocks the call keeps (`hkeep`). The piece of `QTrees` for tree `t`'s runs at the cut
after `coarsen`. -/
theorem vecLive_coarsen (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem) {σr σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σr d1)
    (hpool : PoolNow σ0 m0 σr T pool wp cell sc (freedB a) d1.dmem)
    (hkeep : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σr.live)
    (hla : LiveApart σ' d2.dmem) {p : BitVec 64} {cap : Nat} (hcap : cap < 2 ^ 64)
    (hc : (cap = 0 ∧ σ'.live = σr.live) ∨
      (cap ≠ 0 ∧ Handed Sr σr σ' (fun _ ↦ False) d1 d2 p (16 * cap) ∧ σ'.live = (p, 16 * cap) :: σr.live)) :
    RL.VecLive (RL.Blk σ0 m0 T pool wp cell sc a) σ' 16 (BitVec.ofNat 64 cap) p := by
  have hn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
  rcases hc with ⟨rfl, -⟩ | ⟨h0, hH, hlv⟩
  · exact .inl rfl
  · refine .inr ?_
    rw [hn, hlv]
    exact ⟨List.mem_cons_self .., RL.Blk.handed hpre hSr hl hd hk0 hrt hpool (fun _ h => h.elim)
      (by omega) hH hla hlv hkeep⟩

/-- **`memcpy(dst, src, n)` from a cut of `Q`** into the stack (the trees' states' copies at 1808):
its destination in the leaf's call ranges `clim`, which are the stack's; `pcall` with the callee's
scratch stack its footprint, `PQ` after it by `PQ.stack`. The leaf's writes the stack's (`lim`),
`memcpy`'s precondition (`hPc`) and, after it, `B`'s new regions, aliases and bounds and `X'` given. -/
theorem q_memcpy (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sm : Nat} (hSm : Sm + 3200 ≤ S) (hmc : MemcpySpec Sm) {A B : Cut2} (hAs : Std A)
    (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclimS : ∀ x, InLim (A.envAt k g st.data) clim x → scratchRet m0 S x)
    (hdst : ∀ x, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat x → InLim (A.envAt k g st.data) clim x)
    (hPc : MemcpyPre st1.data)
    (hownS : ∀ r, 25 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hB : ∀ st2 : MachineState, UpToScratch Sm MemcpyPost st1.data st2.data → st2.data.df = false →
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st2.data → X σr g st.data →
        X' σr (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  let env := A.envAt k g st.data
  have hw : writesWithin Sy lim = true := E.writes_of_call hok
  have hso := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans hb.df
  have hstk : ∀ y, scratch st1.data Sm y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSm hb.loc hr (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  refine pcall hpre hS hAs hBs hA hm hpc hmc ⟨hPc, callee_stackOk hpre hSm hb.loc hr hk0, hdf1⟩ hok hkeys hres
    hlim (Rc := scratch st1.data Sm) fun st2 ⟨⟨⟨d, ⟨hrax, hby, hsoD, hsv⟩, hsoS⟩, hk2⟩, hdf2⟩ => ?_
  obtain ⟨hfr, hal, hbd, hX'⟩ := hB st2 ⟨⟨d, ⟨hrax, hby, hsoD, hsv⟩, hsoS⟩, hk2⟩ hdf2
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun x => InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat x ∨ scratch st1.data Sm x) :=
    fun x hx => (hsoS x fun h => hx (.inr h)).trans (hsoD x fun h => hx (.inl h))
  refine ⟨⟨fun x hx => hso2 x fun h => hx (h.elim (fun h => .inl (hdst x h)) fun h => .inr (.inl h)),
    fun x h => .inl (callee_out hpre hSm hb.loc hr h),
    fun r b n hbr i hi => E.callee_apart hpre hSm hAs hA hr (fun r hrb h8 h9 b n hbr i hi => by
      rcases hAborn r hrb with h | h | h
      · exact absurd h h8
      · exact absurd h h9
      · exact hownS r h b n hbr i hi) hbr hi,
    hk2, fun r hr => hsv.1 r hr⟩, hfr, hal, hbd, hdf2, ?_⟩
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb hdf1
  have hq1 := hA.p.2.stack hpre hb1 (fun _ _ => rfl) hso hk1 hR (X' := fun σr _ _ => X σr g st.data) fun σr _ h => h
  exact hq1.stack hpre (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hso2 hk2
    (fun x hx => hx.elim (fun h => hclimS x (hdst x h)) (hstk x)) fun σr hrt hx => hX' σr hrt hx

/-- **`PQ` across a runtime call that takes the moved-out block** `mb` (`do_reserve_and_handle` on the
`Vec` it moved into, in the stack): `PQ.rtCall` with the live blocks kept but `mb`, `G` the stack's or
`mb`'s bytes. `mb` is live at `PQ`'s `σ`, memory a call may change, another entry than every block of
the call's and than the proof's (`MovedApart`); the `ProverState` after the call given (`PsAt`, in
`hcall`). -/
theorem PQ.rtCallM (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hb : Base m0 g' d2) (hg : ∀ j, PQG j → g' j = g j)
    {σ : RtState} (hσ : PQRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d1) {mb : BitVec 64 × Nat}
    (hmb : mb ∈ σ.live) (hmb0 : 0 < mb.2)
    (hheap : ∀ i < mb.2, RtMem σ0 T sc.lines m0.dmem (mb.1 + BitVec.ofNat 64 i) ∨
      InRegions (freedB a) (mb.1 + BitVec.ofNat 64 i)) (hmv : MovedApart m0 T sc a g d1 mb)
    {G : BitVec 64 → Prop} (hG : ∀ x, G x → scratchRet m0 S x ∨ InRange mb.1 mb.2 x)
    (hcall : ∃ σ', RtPost rt Sr σ σ' G d1 d2 ∧ (∀ b ∈ σ.live, b ≠ mb → b ∈ σ'.live) ∧
      (∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
      RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2 ∧ R.PsAt S σ0 m0 T sc a σ' (reg m0 .rdx) held bytes d2 ∧
      X' σ' g' d2) :
    PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g' d2 := by
  have hl := h.base.loc
  obtain ⟨hrt, hlive, hlo, hpool, hcl, hpsAt, hly, -⟩ := hσ
  obtain ⟨σ', hpost, hkl, hnl, hrt', hps', hx'⟩ := hcall
  have hla := hrt.2.1.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- `mb`'s bytes: memory a call may change, off the stack -/
  have hmH : ∀ x, InRange mb.1 mb.2 x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    exact hheap i hi
  /- a live block of the call's misses `G` -/
  have hGc : ∀ b, R.CallBlk T sc a g d1 b → b ∈ σ.live → ∀ y, InRange b.1 b.2 y → G y →
      (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) → False := fun b hb hl y hy hg hH =>
    (hG y hg).elim (rtMemT_not_stack hpre hH) (hmv.apart hla hmb hb hl hy)
  have hR : ∀ x, (σ.own x ∨ scratch d1 Sr x ∨ G x ∨ (d1.dmem.get? x).isNone) →
      RtFoot σ Sr d1 x ∨ G x := fun x hx => by
    rcases hx with hx | hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
    · exact .inr hx
    · exact .inl (.inr (.inr hx))
  obtain ⟨hpa, hca⟩ := apartFrame h.proofApart h.callApart
    (fun j hj => hg j (hj.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))))
    hpost.2.2.2.1
    (fun i hi hx => by
      have hxr : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) :=
        inRange_add_self (by omega)
      have hps : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
          (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ R.ps_mem, hxr⟩
      rcases hR _ hx with (hx | hx | hx) | hx
      · exact R.psRc_not_own hpre hrt (.inl hxr) hx
      · exact regionsRc_not_stack hpre hps (hstk _ hx)
      · obtain ⟨pv, hP, -, -⟩ := hpsAt
        have hm := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP _ (List.mem_cons_self ..) (240 + i)
          (show 240 + i < 288 by omega)
        rw [Option.isNone_iff_eq_none.mp hx] at hm
        cases hm
      · rcases hG _ hx with h | h
        · exact regionsRc_not_stack hpre hps h
        · exact R.psRc_not_heap hpre (.inl hxr) (hmH _ h))
    (fun t j hj i hi hx => by
      obtain ⟨ls, ⟨hlen, hc, hlv, hnew, -⟩, -⟩ := hly t
      have hi' : 24 * j + i < 24 * (g (120 + 3 * t.val)).toNat := by omega
      rw [off, addr_add] at hx
      rcases hR _ hx with hx | hx
      · exact R.blk_not_foot hpre hSr hl hd hla hlv (hnew.mono fun _ => taken_freed) hi' hx
      · exact hGc _ (.inl ⟨t, .inl rfl⟩) hlv _ (inRange_add_self hi') hx
          ((hnew.2.2 _ hi').1.imp_right taken_freed))
    fun i hi o _ ho hx => by
      have hf : PoolFoot T pool wp cell sc (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
        .inr (.inr (.inr (.inr ⟨i, hi, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))⟩)))
      obtain ⟨lines, hpr, -⟩ := hpool
      rcases hR _ hx with hx | hx
      · exact foot_not_pool hpre hSr hl hd hrt hpr hf hx
      · rcases hG _ hx with h | h
        · exact PoolFoot.not_stack hpre h hf
        · exact R.heap_not_pool hpre (hmH _ h) hf
  /- a block of the call's of positive size is not `mb` -/
  have hne : ∀ b, R.CallBlk T sc a g d1 b → b ≠ mb := fun b hb e => by
    rcases Nat.eq_zero_or_pos b.2 with h0 | h0
    · rw [e] at h0; omega
    · exact hmv.1 b hb h0 e
  have h201 := hg 201 (.inr (.inr (.inr (.inr (.inl rfl)))))
  refine ⟨hb, onesG_keep h.ones fun j h1 h2 => hg j (.inr (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))),
    by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [h201]; exact h.layer,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, h.rest, hpa, hca, σ', hrt',
    fun b hb0 h1 h2 => hkl b (hlive b hb0 h1 h2) fun e => ?_,
    fun b hb => (hnl b hb).elim (hlo b) id,
    PoolNow.rtCall hpre hSr hl hd hrt hpool hpost (F := fun b => b ≠ mb) (fun b hb hF => hkl b hb hF)
      (fun lines hpr i hi h0 => hne _ (.inr ⟨i, hi, (lines i).2, (lines i).1, (hpr.1.2.2.2.1 i hi).1.2.1,
        (hpr.1.2.2.2.1 i hi).1.2.2.1, h0, rfl⟩))
      (fun x hx hf => (hG x hx).elim (fun h => PoolFoot.not_stack hpre h hf)
        fun h => R.heap_not_pool hpre (hmH _ h) hf)
      (fun _ _ ⟨q, hq, hm⟩ e => by
        subst e
        exact poolMem_not_rtMem hpre hm (hmH q hq)) hrt',
    fun t => ?_, hps', fun t => ?_, hx'⟩
  · -- a block live at the entry the call may not take is not `mb`
    subst e
    obtain ⟨i, hi⟩ : ∃ i, i < b.2 := ⟨0, hmb0⟩
    refine R.live0_not_freed hpre hb0 h1 h2 hi ?_
    rcases hheap i hi with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, hx⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
    · exact .inr (.inr ⟨r, List.mem_append_left _ hr, hx⟩)
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    refine (hcl t).keepF hpost.1.2 hpost.2.2.2.1 (fun hn hlv i hi hx => ?_)
      (fun hn hlv => hkl _ hlv (hne _ (.inl ⟨t, .inr (.inr ⟨hn, rfl⟩)⟩))) hpost.2.2.1.1
    rcases hcl t with h0 | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
    · exact hn h0.1
    rcases hx with hx | hx | hx | hx
    · exact hla.1 _ hlv i hi hx
    · exact new_not_stack hpre (hbn i hi).1 (hstk _ hx)
    · exact hGc _ (.inl ⟨t, .inr (.inr ⟨hn, rfl⟩)⟩) hlv _ (inRange_add_self hi) hx
        ((hbn i hi).1.elim (fun h => .inl (.inl h)) fun h => .inl (.inr (.inl h)))
    · have hm := hmp i hi
      rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (121 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))), h201]
    obtain ⟨ls, hl', hof⟩ := hly t
    exact ⟨ls, R.LayersAt.rtCallF hpre hSr hl hd hl' hla hpost (F := fun b => b ≠ mb)
      (fun b hb => hne b (.inl ⟨t, hb.imp_right .inl⟩)) (fun b hb hF => hkl b hb hF)
      (fun x hx hH b hb hF hin => (hG x hx).elim (rtMemT_not_stack hpre hH) fun hm => by
        have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
          ⟨fun _ _ h => ProverAsm.Commit.X64.Apart.symm h⟩
        exact not_both (hla.2.2 b hb).2.1 (hla.2.2 mb hmb).2.1 (hla.2.1.forall hb hmb hF) hin hm), hof⟩

omit [Host] in
/-- **A `Vec`'s pointer nonzero and 8-aligned** (`ChX`'s round point at 2184): `malloc`'s block of at
least 8 bytes, which is not `0` and has `malloc`'s alignment (`MallocAligned`), or the dangling `8` of an
empty `Vec`. -/
theorem ptr8_of {p : BitVec 64} {n : Nat}
    (h : (p ≠ 0 ∧ 8 ≤ n ∧ MallocAligned n p) ∨ p = 8#64) : p ≠ 0 ∧ p.toNat % 8 = 0 := by
  rcases h with ⟨h0, hn, ha⟩ | rfl
  · exact ⟨h0, ha 3 (by omega) hn⟩
  · decide

/-- **`malloc(n)` from a cut of `Q`** (`q_rtcall`), `n` positive (`hrdi0`, `MallocSpec`'s pre): the call is given nothing; the block it hands out,
if any, is memory a call may change (`handed_from`); after it (`hpost`, from `Allocated`) `B`'s new regions,
aliases and bounds and `X'`. -/
theorem q_malloc (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) {A B : Cut2} (hAs : Std A)
    (hBs : Std B) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) (hrdi0 : 0 < (reg st1.data .rdi).toNat)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim [] [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ []), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hpost : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → X σr g st1.data →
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
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQA rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  refine q_rtcall hpre hS hSr hAs hBs hAborn hAt hA hm hrsp hpc (fun σr => hmal σr) hok hkeys hres hlimS hlim
    (fun x hx => by obtain ⟨q, hq, -⟩ := hx; cases hq) hown hXl
    (fun σr hrt _ => ⟨callee_rtPreM hpre hSr hb.loc hr hk0 hrt, hrdi0, hm.df.trans hb.df⟩) hg
    fun σr hrt hx1 st2 ⟨⟨σ', hal⟩, hdf2⟩ => ?_
  obtain ⟨hfr, hali, hbd, hX'⟩ := hpost σr hrt hx1 st2 σ' hal hdf2
  obtain ⟨hpost', ⟨-, hlv⟩ | ⟨-, hH, -, hlv⟩⟩ := hal
  · exact ⟨σ', fun _ => False, hpost', fun b hb => hlv ▸ hb, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb => .inl (hlv ▸ hb), hdf2, hfr, hali, hbd, hX'⟩
  · refine ⟨σ', fun _ => False, hpost', fun b hb => by rw [hlv]; exact List.mem_cons_of_mem _ hb,
      fun _ h => h.elim, fun _ h => h.elim, fun b hb => ?_, hdf2, hfr, hali, hbd, hX'⟩
    rw [hlv] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr fun _ hx => handed_from hrt hk0 hH (fun _ h => h.elim) hx
    · exact .inl hb


/-- **A dispatch's call** from a cut of `Q` (`l`, its contract at the runtime's state `σ` and the
scratches' lines `L` that `PQ`'s pool holds, which may stop at `Stp`), entered from the local area's
base, the leaf's writes the stack's (`lim`): the call's precondition from the runtime at `σ` along the
dispatches, the pool ready with `L` (`hPc`); after it (`hQc`) the blocks `PQ` reads no worker's line,
`A`'s regions from 25 on apart from the lines, and the runtime at `σ'` with the lines `L'`
(`RtStep`), the callee-saved registers kept, memory changed only on the callee's stack, in memory the
runtime may change and in the leaf's call ranges `clim` (the stack's, `hclimS`), `B`'s new regions,
aliases and bounds and `X'`. The call's effect by `rt_callEffE` (the old lines memory a call may
change, `RtMem.entry`), `PQ` after it by `PQ.dispatch`; the rest as `q_rtcallS`. -/
theorem q_dispatchS (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {Qc : RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    (hspec : ∀ σr L m, Pc σr L m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σr L m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclimS : ∀ x, InLim (A.envAt k g st.data) clim x → scratchRet m0 S x)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    (hPc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      X σr g st1.data → Pc σr L st1.data)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hQc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolReady σr T pool wp cell { sc with lines := L } st1.data.dmem → X σr g st1.data →
      ∀ st2 : MachineState, Qc σr L st1.data st2.data →
        (∀ b, QBlk σ0 m0 T sc a g st1.data b → ∀ i < T, b ≠ lineBlock (L i)) ∧
        (∀ r, 25 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n, ∀ j < T,
          ¬InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∧
        ∃ σ' L', RtStep rt T sc.tbs sc.off σr L σ' L' st1.data st2.data ∧ Saved st1.data st2.data ∧
        SameOutside st1.data.dmem st2.data.dmem (fun x => scratch st1.data Sr x ∨
          RtMem σr T L st1.data.dmem x ∨ InLim (A.envAt k g st.data) clim x) ∧
        st2.data.df = false ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        (RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hb := hA.p.1
  let env := A.envAt k g st.data
  /- the leaf: writes to the stack only -/
  have hw : writesWithin Sy lim = true := E.writes_of_call hok
  have hso := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hq1 := hA.p.2.stack hpre hb1 (fun _ _ => rfl) hso hk1 hR fun σr _ h => hXl σr h
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  obtain ⟨σr, hσ⟩ := hq1.rt
  obtain ⟨hrt, -, hlo, ⟨L, hpr, hLi, -⟩, -, -, -, hx1⟩ := id hσ
  refine pcallS hpre hS hAs hBs hA hm hpc (hspec σr L) (hPc σr L hrt hpr hLi hx1) hok hkeys hres hlim
    (Rc := fun x => RtFoot σr Sr st1.data x ∨ ∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x)
    fun st2 hq => ?_
  obtain ⟨hne, hreg, σ', L', hs, hsv, hso2, hdf2, hfr, hal, hbd, hX'⟩ := hQc σr L hrt hpr hx1 st2 hq
  have hpost := RtStep.rtPost hs hsv hso2
  /- the old lines: memory a call may change -/
  have hE : ∀ x, (∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx =>
    RtMem.entry hrt hLi hk0 (.inr (.inr hx))
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬(RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∨
        ∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) :=
    fun r b n hbr i hi h => by
      rcases h with h | h
      · exact BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) r b n hbr i hi h
      · by_cases hr25 : r < 25
        · exact R.heap_apart hpre hS hAs hAborn hAt hA hA.p.2.task hr25 hbr hi (hE _ h)
        · obtain ⟨j, hj, hx⟩ := h
          exact hreg r (by omega) b n hbr i hi j hj hx
  obtain ⟨hce, -⟩ := rt_callEffE (B := B) (p := p) (g' := gC σ res resM env st2.data) hpre hSr hA hm hr
    (List.Subset.refl _) hrt hpost hE (fun x h => h.elim .inr .inl)
    (fun x _ ho => RtMem.entry hrt hLi hk0 (hs.2.2.2.2.1 x ho)) (RtStep.liveStep hrt hLi hk0 hs) hap
  refine ⟨hce, hfr, hal, hbd, hdf2, ?_⟩
  exact hq1.dispatch hpre hSr hr hk0 (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hσ hpr hLi
    hne ⟨σ', L', hs, hsv, hso2, hX' (RtStep.entry hrt hLi hk0 hs).1⟩
    (fun x h hx => hx.elim
      (fun hx => regionsRc_not_stack hpre ⟨_, List.mem_append_left _ R.ps_mem, hx⟩ (hclimS x h))
      fun hx => regionsRc_not_stack hpre ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩ (hclimS x h))
    (fun x h hf => PoolFoot.not_stack hpre (hclimS x h) hf) fun x h b hb _ hin => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact hlo b hb i hi (hclimS _ h)


/-- **`drain`'s call** from a cut of `Q` between a publication and the join (`PQM`, the `Pool`
written at the offsets `Xo`; `l`, its contract at the runtime's state `σ` and the scratches' lines
`L` that `PoolMid` holds, which may stop at `Stp`), entered from the local area's base, the leaf's
writes the stack's (`lim`): the call's precondition from the runtime at `σ` along the dispatches, the
pool between the publication and the join with `L` (`hPc`); after it (`hQc`) the blocks `PQ` reads no
worker's line (none holds a `Pool` byte: `qrd_apart`), `A`'s regions from 25
on apart from the lines, and the runtime at `σ'` with the lines `L'` (`RtStep`), the callee-saved
registers kept, memory changed only on the callee's stack, in memory the runtime may change and in
the leaf's call ranges `clim`, each the stack's or a `Pool` byte at `Xo` (`hclimP`: `drain`'s
counter), `B`'s new regions, aliases and bounds and `X'`. The call's effect by `rt_callEffE`, `PQM`
after it by `PQM.dispatch`; the rest as `q_dispatchS`. -/
theorem q_drainS (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {Xo : Nat → Prop}
    {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} (hAt : (A.regions g)[24]? = some (g taskG, 1)) {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQM Xo rt S σ0 m0 T pool wp cell sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {Qc : RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    (hspec : ∀ σr L m, Pc σr L m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σr L m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) (hlimS : ∀ q ∈ lim, StackLim q = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    (hclimP : ∀ x, InLim (A.envAt k g st.data) clim x →
      scratchRet m0 S x ∨ ∃ i < poolBytes, Xo i ∧ x = pool + BitVec.ofNat 64 i)
    (hown : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data → ∀ r, 25 ≤ r → ∀ b n,
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hwake : ∀ r ∈ A.born, ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬WakeW σ0 T sc m0 (b + BitVec.ofNat 64 i))
    (hXl : ∀ σr, X σr g st.data → X σr g st1.data)
    (hPc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      PoolMid Xo σ0 m0 σr T pool wp cell sc (freedB a) st1.data.dmem →
      TlsScratch σr T sc.tbs sc.off L st1.data.dmem → LinesIn σ0 m0 T sc (freedB a) L →
      X σr g st1.data → Pc σr L st1.data)
    (hg : ∀ st2 : MachineState, ∀ j, PQG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j)
    (hQc : ∀ σr L, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st1.data →
      TlsScratch σr T sc.tbs sc.off L st1.data.dmem → X σr g st1.data →
      ∀ st2 : MachineState, Qc σr L st1.data st2.data →
        (∀ b, QBlk σ0 m0 T sc a g st1.data b → ∀ i < T, b ≠ lineBlock (L i)) ∧
        (∀ r, 25 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n, ∀ j < T,
          ¬InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∧
        ∃ σ' L', RtStep rt T sc.tbs sc.off σr L σ' L' st1.data st2.data ∧ Saved st1.data st2.data ∧
        SameOutside st1.data.dmem st2.data.dmem (fun x => scratch st1.data Sr x ∨
          RtMem σr T L st1.data.dmem x ∨ LateW σr T wp sc (InLim (A.envAt k g st.data) clim) x) ∧
        Woken T wp σr.thr st1.data.dmem st2.data.dmem ∧
        st2.data.df = false ∧
        Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
        (∀ q ∈ B.aliases.tail,
          q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
          (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
        (∀ q ∈ B.bounds.drop 17,
          (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
        (RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data →
          X' σ' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQM Xo rt S σ0 m0 T pool wp cell sc a kr sp bytes held X' g d)
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hb := hA.p.1
  let env := A.envAt k g st.data
  /- the leaf: writes to the stack only -/
  have hw : writesWithin Sy lim = true := E.writes_of_call hok
  have hso := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hR : ∀ x, InLim env lim x → scratchRet m0 S x :=
    fun x h => E.stackLim_scratch hpre hS hAs hA.fixed hb hlimS h
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hq1 := PQP.stack hpre (plStack_mid hpre) hA.p.2 hb1 (fun _ _ => rfl) hso hk1 hR fun σr _ h => hXl σr h
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  obtain ⟨σr, hσ⟩ := hq1.rt
  obtain ⟨hrt, -, hlo, hmid, -, -, -, hx1⟩ := id hσ
  obtain ⟨L, hts, hLi⟩ := hmid.lines
  refine pcallS hpre hS hAs hBs hA hm hpc (hspec σr L) (hPc σr L hrt hmid hts hLi hx1) hok hkeys hres hlim
    (Rc := fun x => RtFoot σr Sr st1.data x ∨
      ((∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) ∨ WakeW σ0 T sc m0 x))
    fun st2 hq => ?_
  obtain ⟨hne, hreg, σ', L', hs, hsv, hso2, hwk, hdf2, hfr, hal, hbd, hX'⟩ := hQc σr L hrt hts hx1 st2 hq
  have hpost := RtStep.rtPost hs hsv hso2
  /- the old lines: memory a call may change -/
  have hE : ∀ x, (∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx =>
    RtMem.entry hrt hLi hk0 (.inr (.inr hx))
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬(RtFoot σr Sr st1.data (b + BitVec.ofNat 64 i) ∨
        ((∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (b + BitVec.ofNat 64 i)) ∨
          WakeW σ0 T sc m0 (b + BitVec.ofNat 64 i))) :=
    fun r b n hbr i hi h => by
      rcases h with h | h | h
      · exact BL.rt_apart hpre hS hSr hAs hAborn hAt hA hA.p.2.task hk1 hr hrt (hown σr hrt) r b n hbr i hi h
      · by_cases hr25 : r < 25
        · exact R.heap_apart hpre hS hAs hAborn hAt hA hA.p.2.task hr25 hbr hi (hE _ h)
        · obtain ⟨j, hj, hx⟩ := h
          exact hreg r (by omega) b n hbr i hi j hj hx
      · by_cases hbn : r ∈ A.born
        · exact hwake r hbn b n hbr i hi h
        · exact hA.outer r b n hbr hbn i hi (.inr (.inr (.inr (.inr h))))
  obtain ⟨hce, -⟩ := rt_callEffO (B := B) (p := p) (g' := gC σ res resM env st2.data) hpre hSr hA hm hr
    (List.Subset.refl _) hrt hpost
    (E := fun x => (∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 x) ∨ WakeW σ0 T sc m0 x)
    (fun x h => h.elim (fun h => rtMem_out (List.Subset.refl _) (hE x h)) fun h => .inl (.inr (.inr (.inr (.inr h)))))
    (fun x h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl
      fun h => .inr (.inr (late_wake hpre hmid.threads h)))
    (fun x _ ho => RtMem.entry hrt hLi hk0 (hs.2.2.2.2.1 x ho)) (RtStep.liveStep hrt hLi hk0 hs) hap
  refine ⟨hce, hfr, hal, hbd, hdf2, ?_⟩
  exact PQM.dispatch hpre hSr hpw hq1 hr hk0 (Base.next (fun j hj => gC_base hkeys hres hj) hb hdf2) (hg st2) hσ
    hts hLi hne ⟨σ', L', hs, hsv, hso2, hX' (RtStep.entry hrt hLi hk0 hs).1⟩ hwk
    (fun x h hx => by
      rcases hclimP x h with h' | ⟨i, hi, -, rfl⟩
      · exact hx.elim
          (fun hx => regionsRc_not_stack hpre ⟨_, List.mem_append_left _ R.ps_mem, hx⟩ h')
          fun hx => regionsRc_not_stack hpre ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩ h'
      · exact (pool_off hpre ⟨hmid.1, inRange_add_self hi⟩).2.1 (hx.elim
          (fun hx => ⟨_, List.mem_append_left _ R.ps_mem, hx⟩)
          fun hx => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩))
    (fun x h hf => by
      rcases hclimP x h with h' | h'
      · exact (PoolFoot.not_stack hpre h' hf).elim
      · exact h')
    fun x h b hb hQ hin => by
      rcases h with h | h
      · rcases hclimP x h with h' | ⟨i, hi, -, rfl⟩
        · obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hin
          subst e
          exact hlo b hb j hj h'
        · exact qrd_apart hpre hσ hq1.task hQ (.inr (BL.pool_free hpre hmid.1 (inRange_add_self hi))) hin
      · exact qrd_apart hpre hσ hq1.task hQ (.inr (BL.wake_free hpre (late_wake hpre hmid.threads h))) hin
end

end

end ProverAsm.Bus.X64.Products.Q
