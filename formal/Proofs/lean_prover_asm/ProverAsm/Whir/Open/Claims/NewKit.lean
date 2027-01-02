module

public import ProverAsm.Whir.Open.Claims.PushKit
public import ProverAsm.Whir.Open.Claims.Search
public import ProverAsm.Whir.Open.Calls.Memalign
public import ProverAsm.Whir.Open.Copy
import ProverAsm.Heavy

/-!
# More calls from a state with the terms half built

- `go_memalign`: `posix_memalign` with its out word in the frame. The new block is one of the body's other blocks.
- `go_copy`: `memcpy` into one of them from another held block.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' : List (Nat × Nat)} {L : List (Nat × Nat)}
  {s0 c : MachineState} {calls : List LibSite} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- **`posix_memalign`** of `N` bytes aligned to 64, at directive `i`, with its out word at the frame's offset `o`. `L`: the frame's ranges that the code before the call wrote since the state `m`. -/
theorem go_memalign (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmem : PosixMemalignSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) {o : Nat} (ho : o + 8 + 48 ≤ openFrame) (hL : keepsAll (L ++ [(o, o + 8)]) = true)
    (hk : keepsWords (L ++ [(o, o + 8)]) more' = true) (hs : ∀ w ∈ more', w ∈ more) (hpc : c.pc = Kraken.label! "posix_memalign") {i N : Nat} (hret : retOf c.data = Host.addrOf (k + (i + 1)))
    (hi : (i, some "posix_memalign@GOTPCREL") ∈ callsIn code 0 code.length) (hdi : reg c.data .rdi = ofr m0 o) (hsi : reg c.data .rsi = BitVec.ofNat 64 64) (hdx : (reg c.data .rdx).toNat = N) (h0 : 0 < N) (hr : Reaches s0 c)
    (cont : ∀ r σ'', r.pc = Host.addrOf (k + (i + 1)) → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → Same m0 a.ps (L ++ [(o, o + 8)]) own m.dmem r.data.dmem →
      Same m0 a.ps [(o, o + 8)] own c.data.dmem r.data.dmem → Reaches s0 r →
      ((reg r.data .rax).setWidth 32 ≠ 0 ∧ (∀ z, Reaches r z → (z.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg z.data .rdi ≠ 0) → StageStop (openStage k calls) s0 z) ∧ Built' σ'' own x Te F more' r.data) ∨
        ((reg r.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, OfrWord m0 o q.toNat r.data ∧ q.toNat % 64 = 0 ∧ (q, N) ∉ own ∧ Built' σ'' ((q, N) :: own) ((q, N) :: x) Te F more' r.data) → Eventually (step1 Host.exe) R r) :
    Eventually (step1 Host.exe) R c := by
  obtain ⟨hk1, hs1⟩ := hc
  refine memalign_step E.home E.args hmem hSr (by decide) (by decide) hk1 hpc ho hdi hsi ⟨by decide, 6, by decide, rfl⟩ hdx h0 hr fun r σ2 hpc2 hsp2 hst her hr2 hx ↦ ?_
  have h2 : Same m0 a.ps [(o, o + 8)] own c.data.dmem r.data.dmem := ⟨hst.2.1, hst.2.2.1, hst.2.2.2⟩
  have h3 : Same m0 a.ps (L ++ [(o, o + 8)]) own m.dmem r.data.dmem := hs1.trans h2 fun _ h ↦ h
  have hw : ∀ w ∈ more', OfrWord m0 w.1 w.2 r.data := h3.words hk fun w hw ↦ B.mid.more w (hs w hw)
  have h4 : Same m0 a.ps (L ++ [(o, o + 8)]) (own.filter (· ∉ x)) m.dmem r.data.dmem := ⟨h3.frame, h3.held.sub fun b hb ↦ (List.mem_filter.mp hb).1, h3.state⟩
  have hnx := (List.nodup_append.mp B.busy_nodup).1
  refine cont r σ2 (hpc2.trans hret) hst.1 h3 h2 hr2 (hx.imp (fun ⟨h0, why, hk2⟩ ↦ ⟨h0, fun z hz hf ↦ memalign_refused hi hr hpc hret her hpc2 hsp2 h0 hz ⟨hf.1, hf.2, why⟩, ?_⟩) fun ⟨h0, q, hq, hal, hnew, hk2⟩ ↦ ⟨h0, q, hq, hal, hnew, ?_⟩)
  · exact B.quiet hk2 h4 hL (fun _ hb _ ↦ hb) (fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)) hnx (fun _ hb ↦ .inl hb) hw
  · refine B.quiet hk2 h4 hL (fun _ hb _ ↦ List.mem_cons_of_mem _ hb) (fun b hb ↦ ?_) (List.nodup_cons.mpr ⟨fun hx ↦ hnew (B.mid.held _ (List.mem_append_left _ hx)), hnx⟩) (fun b hb ↦ ?_) hw
    · exact (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (B.mid.held b (List.mem_append_left _ hb))
    · exact (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ hnew)) .inl

/-- **`memcpy`** of `n` bytes into the body's block `b` from the held block `b'`. -/
theorem go_copy (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hcpy : MemcpySpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hL : keepsAll L = true) (hk : keepsWords L more' = true)
    (hs : ∀ w ∈ more', w ∈ more) {b b' : BitVec 64 × Nat} {n : Nat} (hb : b ∈ x) (hb' : b' ∈ own) (hne : b ≠ b') (h0 : 0 < n) (hn : n ≤ b.2) (hn' : n ≤ b'.2) (hpc : c.pc = Kraken.label! "memcpy")
    (hdi : reg c.data .rdi = b.1) (hsi : reg c.data .rsi = b'.1) (hdx : (reg c.data .rdx).toNat = n) (hr : Reaches s0 c)
    (cont : ∀ r, r.pc = retOf c.data → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → (∀ i < n, r.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = m.dmem.get? (b'.1 + BitVec.ofNat 64 i)) →
      Same m0 a.ps L (own.filter (· ≠ b)) m.dmem r.data.dmem → Same m0 a.ps [] (own.filter (· ≠ b)) c.data.dmem r.data.dmem → Reaches s0 r → Built' σ' own x Te F more' r.data → Eventually (step1 Host.exe) R r) :
    Eventually (step1 Host.exe) R c := by
  obtain ⟨hk1, hs1⟩ := hc
  have hbo : b ∈ own := B.mid.held b (List.mem_append_left _ hb)
  have hl := block_lent E.home hk1 (by decide) hSr hbo (o := 0) (k := n) (by omega)
  have hsp := spot_block (Sr := Sr) (F := openFrame) (old := []) E.home E.args hk1 (by decide) hSr (fun _ h ↦ (nomatch h)) hbo (fun h ↦ (nomatch h)) (o := 0) (k := n) (by omega)
  have hap := own_apart (a := a) hk1 hbo hb' hne (o := 0) (o' := 0) (n := n) (n' := n) (by omega) (by omega) h0 h0
  simp only [off_zero] at hl hsp hap
  obtain ⟨hw, hD⟩ := hl _ List.mem_cons_self
  obtain ⟨l1, l2, -⟩ := own_live hk1 hb'
  refine copy_step E.home hk1 (by decide) (by decide) hSr hdi hdx h0 hw hD hr hcpy hpc hsi (fun i hi ↦ l1 i (by omega)) (by unfold NoWrap at *; omega) hap fun r hpc2 hk2 hsv hcp hso hr2 ↦ ?_
  have hf : ∀ c ∈ own.filter (· ≠ b), c ∈ own ∧ c ≠ b := fun c hc ↦ by simpa [List.mem_filter] using hc
  have hsub : ∀ {q}, InRange b.1 n q → InRange b.1 b.2 q := fun hq ↦ Nat.lt_of_lt_of_le hq hn
  have h2 : Same m0 a.ps [] (own.filter (· ≠ b)) c.data.dmem r.data.dmem :=
    ⟨fr_out E.home hk1 hSr hso E.args hsp.fr, own_out E.home hk1 hSr hso (fun c hc ↦ (hf c hc).1) fun c hc q hq hq' ↦ (hf c hc).2 (own_eq hk1 (hf c hc).1 hbo hq (hsub hq')), ps_out E.home hk1 hSr hso hsp.ps⟩
  have h3 : Same m0 a.ps L (own.filter (· ≠ b)) m.dmem r.data.dmem := List.append_nil L ▸ (show Same m0 a.ps L (own.filter (· ≠ b)) m.dmem c.data.dmem from ⟨hs1.frame, hs1.held.sub fun c hc ↦ (hf c hc).1, hs1.state⟩).trans h2 fun _ h ↦ h
  refine cont r hpc2 hsv (fun i hi ↦ (hcp i hi).trans (hs1.held b' hb' _ (inRange_lt' (by omega)))) h3 h2 hr2 ?_
  refine B.quiet hk2 ⟨h3.frame, h3.held.sub fun c hc ↦ ?_, h3.state⟩ hL (fun _ hb _ ↦ hb) (fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)) (List.nodup_append.mp B.busy_nodup).1 (fun _ hb ↦ .inl hb) (h3.words hk fun w hw ↦ B.mid.more w (hs w hw))
  obtain ⟨y1, y2⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨y1, by simpa using fun e : c = b ↦ of_decide_eq_true y2 (e ▸ hb)⟩

end

#guard_axioms go_memalign
#guard_axioms go_copy

end ProverAsm.Whir.Open.Claims
