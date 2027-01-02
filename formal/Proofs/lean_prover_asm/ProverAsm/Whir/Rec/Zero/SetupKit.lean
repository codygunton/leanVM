module

public import ProverAsm.Whir.Rec.Weights.FoldPair
public import ProverAsm.Whir.Rec.Commit.RoWalk
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Kit.Slot
import ProverAsm.Heavy

/-!
# What the setup before the levels reads (x86-64)

The regions of the call's arguments and the constants, as regions that a walk reads; a walk that knows vector registers and reads the stack argument; the numbers of the first level.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {f k : Nat} {st s0 : MachineState}

/-- **A region of the arguments**, but the `ProverState`'s: a walk may read it, and its words are those of the entry. -/
theorem region_ok (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) {r : BitVec 64 × Nat}
    (hr : r ∈ a.regions.tail) (h0 : 0 < r.2) (hm : Mapped m0.dmem r.1 r.2) :
    ReadOk S 8 m0 m.dmem r ∧ ∀ {o v : Nat}, o + 8 ≤ r.2 → WordAt m0.dmem (off r.1 o) 8 v → WordAt m.dmem (off r.1 o) 8 v := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hE.pre
  have hr' : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail hr))
  have h1 := hreg.1 r hr'
  refine ⟨⟨h0, h1.1.1, fun i hi ↦ ?_, fun q hq ↦ ⟨Fragment.not_scratchRet_of_offStack hrt.1 h1.1 hq, fun h ↦ (hE.arg.2.2 q h).2.1 ?_⟩⟩, fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ ?_⟩
  · rw [arg_keep hE hk hr (hm i hi) (inRange_lt' hi)]
    exact hm i hi
  · obtain ⟨r', h2, h3⟩ : InRegions (a.regions ++ a.owned ++ a.psBufs.blocks) q := ⟨r, hr', hq⟩
    exact ⟨r', by simp only [List.mem_append] at h2 ⊢; rcases h2 with (h2 | h2) | h2 <;> simp [h2], h3⟩
  · refine arg_keep hE hk hr (hw.1 i hi) ?_
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)

/-- Two regions of the arguments are apart. -/
theorem regions_apart (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : Apart a.data proverDataBytes a.config whirConfigBytes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hE.pre
  have h := hreg.2
  rw [List.append_assoc, List.pairwise_append] at h
  have h := h.1
  unfold RecArgs.regions at h
  rw [List.pairwise_append] at h
  have h := h.1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.2.2.2.2.1 (a.config, whirConfigBytes) rfl

/-- **A constant of the body**, as a region that a walk reads. -/
theorem const_region (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) {l : Label} {v : Nat} (hl : (l, wordBytes (UInt64.ofNat v)) ∈ recTables) (hv : v < 2 ^ 64) :
    Extra S m0 m [(addrOf l, 8)] ∧ WordAt m.dmem (addrOf l + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 v).toNat := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  have hl' : (l, wordBytes (UInt64.ofNat v)) ∈ recTables ++ calleeTables := List.mem_append_left _ hl
  have hro : (addrOf l, 8) ∈ readOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl', rfl⟩))
  obtain ⟨⟨hb, -⟩, -, h2, -⟩ := htab _ hl'
  have h2 : NoWrap (addrOf l) 8 := h2
  have hin : ∀ q, InRange (addrOf l) 8 q → InRegions readOnly q := fun q hq ↦ ⟨_, hro, hq⟩
  refine ⟨⟨fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨fun i hi ↦ (R.now H hk (hin _ (inRange_lt' hi))).2.1, h2, Nat.succ_pos _⟩, fun r hr q hq ↦ ?_, List.pairwise_singleton _ _⟩, ?_⟩
  · rw [List.mem_singleton.mp hr] at hq
    exact (R.now H hk (hin q hq)).2.2.2.2.2
  · have h0 : WordAt m0.dmem (addrOf l) 8 v := ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨hv, hb⟩
    rw [nat64 hv, show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _]
    exact h0.of_agree fun i hi ↦ (R.now H hk (hin _ (inRange_lt' hi))).1

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own ro : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {f k : Nat} {A : Cut2} {g : Nat → BitVec 64} {st s0 : MachineState}

/-- The address of a region besides the frame. -/
theorem reads_base (hA : Reads A recFrame 8 S m0 st.data.dmem g ro) {i : Nat} {r : BitVec 64 × Nat} (h : ro[i]? = some r) : (A.envAt k g st.data).base (i + 1) = r.1 := by
  show (((A.regions g)[i + 1]?).map (·.1)).getD 0 = _
  rw [hA.rs, List.getElem?_cons_succ, h]
  rfl

/-- **A walk that reads `ro` and the stack argument**, with known vector registers. -/
theorem reg_walk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hA : Reads A recFrame 8 S m0 st.data.dmem g ro)
    (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run recCode jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.n = 8 ∧ ((w.r = 0 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k g st.data)).toNat st.data) ∨
      WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat))
    (hl : A.labels = []) (ha : A.aliases = []) (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : A.bounds = [])
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hp hw hpc (hA.wf H hAr h hS) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hv fun p hp ↦ ?_) hret hr cont
  · obtain ⟨h1, h2⟩ := hwords w hw
    have h3 : WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat := by
      rcases h2 with ⟨h0, h2, h3⟩ | h2
      · rw [h0]
        have e := hA.ptr (k := k) (w.off - 8)
        rw [Nat.sub_add_cancel h2] at e
        rw [e]
        exact h3
      · exact h2
    have hx := known_word h3 (i := i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  · rw [hl] at hp; cases hp
  · rw [ha] at hp; cases hp
  · rw [hb] at hp; cases hp

end

/-- **The first level of the ladder**: there is one, and the codeword's rows are fewer than `2 ^ 64`. -/
theorem ladder_first : ∀ μ < 31, ∀ ρ < 5, ((Whir.ladder μ ρ).all fun l ↦ Nat.ble 1 l.length && Nat.blt ((l.map (·.logInvRate)).headD 0 + μ - (l.map (·.fold)).headD 0) 64) = true := by decide +kernel

end

#guard_axioms region_ok
#guard_axioms const_region
#guard_axioms reg_walk

end ProverAsm.Whir.Rec.Zero
