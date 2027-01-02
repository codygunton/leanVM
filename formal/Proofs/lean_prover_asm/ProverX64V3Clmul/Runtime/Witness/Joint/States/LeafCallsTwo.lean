module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
public import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
public import ProverAsm.Bus.X64.LeafFns.Contract
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Witness.BusEntry
import ProverAsm.Witness.ColdLibFacts
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Heavy

/-!
# States at the entries of `leaf::push_terms` and `leaf::accumulate_form`, with two threads

`push_two`, `accumulate_two`: on the host `host2` with the one model library (`States/BusCalls.lean`), the premises of the contracts `PushTermsAbort` and `AccumulateAbort` hold at a state with a ready
pool of two threads, each time for a `Sum` and a full `Vec` whose buffer is a block of the library, so that the function recurses, grows the `Vec` and frees its old buffer. So neither contract is true
because its premises contradict each other.

The states are built, not reached by a run.
-/

namespace ProverAsm.Witness.LeafTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LayoutBuild (usz_ws length_ws)
open ProverAsm.Witness.BusEntry (holdsAt_append)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LeafFns
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

@[expose] public section

/-- The words of a region. -/
def ent (a : BitVec 64) (l : List Nat) : Ent := (a, 8 * l.length, l.flatMap w)

/-! ## `push_terms` -/

/-- A `Sum` of one `Scaled` column. -/
def cP : ProverAsm.Model.Bus.Leaves.Coord := .sum [.scaled 1 1]

/-- The terms: one, of column `0`. -/
def tP : Array ProverAsm.Model.Bus.Leaves.Term := #[(.col 0, 1)]

/-- The coordinate's words, and its term's. -/
def inP : List Ent := [ent 0x20210000#64 [6, 1, 0x20211000, 1], ent 0x20211000#64 [2, 1, 1, 0]]

/-- The call's words: also `w`, the constant, the `Vec` and its buffer. -/
def esP : List Ent := inP ++ [ent 0x20212000#64 [1, 0, 0], ent 0x20213000#64 [1, 0, 0], ent 0x20214000#64 [1, 0x10000520, 1],
  ent 0x10000520#64 [0, 0, 0, 1, 0, 0]]

def mP (d : DataMem) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x20210000, rsi := 0x20212000, rdx := 0, rcx := 0x20214000, r8 := 0x20213000 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-! ## `accumulate_form` -/

/-- A `Sum` of a `Scaled` column and a product. -/
def cA : ProverAsm.Model.Bus.Balance.Coord := .sum [.scaled 1 1, .prod 1 2 1]

/-- A form over four columns, with one product. -/
def fA : ProverAsm.Model.Bus.Balance.BusForm := ⟨#[1, 0, 0, 0], [(1, 2, 1)], 0⟩

def inA : List Ent := [ent 0x20210000#64 [6, 2, 0x20211000, 2], ent 0x20211000#64 [2, 1, 1, 0, 3, 1, 2, 1]]

/-- The call's words: also `w`, the form, its products and its coefficients. -/
def esA : List Ent := inA ++ [ent 0x20212000#64 [1, 0, 0], ent 0x20214000#64 [4, 0x10000560, 4, 1, 0x10000520, 1, 0, 0, 0],
  ent 0x10000520#64 [1, 2, 1, 0, 0], ent 0x10000560#64 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def mA (d : DataMem) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x20210000, rsi := 0x20212000, rdx := 0, rcx := 0x20214000 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The places of entries. -/
def regsOf (es : List Ent) : List (BitVec 64 × Nat) := es.map fun e ↦ (e.1, e.2.1)

end

public section

variable {d : DataMem} {a : BitVec 64}

theorem part (l1 l2 l3 : List Nat) (h : HoldsAt d a ((l1 ++ l2 ++ l3).flatMap w)) :
    HoldsAt d (off a (8 * l1.length)) (l2.flatMap w) := by
  rw [List.flatMap_append, List.flatMap_append] at h
  have := (holdsAt_append (holdsAt_append h).1).2
  rwa [length_ws] at this

theorem oneE : (1 : E).toBytes = [1, 0, 0].flatMap w := by decide +kernel
theorem zeroE : (0 : E).toBytes = [0, 0, 0].flatMap w := by decide +kernel
theorem oneK : (1 : K).toBytes = [1].flatMap w := by decide +kernel
theorem coefsE : [(1 : E), 0, 0, 0].flatMap E.toBytes = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].flatMap w := by decide +kernel

theorem off0 : off a 0 = a := BitVec.add_zero a

/-- **The coordinate** in each memory with its words. -/
theorem coordP (h : ∀ e ∈ inP, HoldsAt d e.1 e.2.2) : TCoordAt d 0x20210000#64 cP := by
  have h1 : HoldsAt d 0x20210000#64 ([6, 1, 0x20211000, 1].flatMap w) := h _ (.head _)
  have h2 : HoldsAt d 0x20211000#64 ([2, 1, 1, 0].flatMap w) := h _ (.tail _ (.head _))
  refine ⟨usz_ws h1 0 6 (by decide) rfl rfl (by decide), 0x20211000#64, ⟨1, usz_ws h1 1 1 (by decide) rfl rfl (by decide),
    usz_ws h1 2 0x20211000 (by decide) rfl rfl (by decide), usz_ws h1 3 1 (by decide) rfl rfl (by decide), by decide, by decide,
    by decide, by decide⟩, by unfold NoWrap; decide, ⟨usz_ws h2 0 2 (by decide) rfl rfl (by decide),
    usz_ws h2 1 1 (by decide) rfl rfl (by decide), ?_⟩, trivial⟩
  rw [oneK]
  exact part [2, 1] [1] [0] h2

theorem coordA (h : ∀ e ∈ inA, HoldsAt d e.1 e.2.2) : ProverAsm.Contract.Bus.Balance.CoordAt d 0x20210000#64 cA := by
  have h1 : HoldsAt d 0x20210000#64 ([6, 2, 0x20211000, 2].flatMap w) := h _ (.head _)
  have h2 : HoldsAt d 0x20211000#64 ([2, 1, 1, 0, 3, 1, 2, 1].flatMap w) := h _ (.tail _ (.head _))
  refine ⟨usz_ws h1 0 6 (by decide) rfl rfl (by decide), 0x20211000#64, ⟨2, usz_ws h1 1 2 (by decide) rfl rfl (by decide),
    usz_ws h1 2 0x20211000 (by decide) rfl rfl (by decide), usz_ws h1 3 2 (by decide) rfl rfl (by decide), by decide, by decide,
    by decide, by decide⟩, by unfold NoWrap; decide, ⟨usz_ws h2 0 2 (by decide) rfl rfl (by decide),
    usz_ws h2 1 1 (by decide) rfl rfl (by decide), ?_⟩, ⟨usz_ws h2 4 3 (by decide) rfl rfl (by decide),
    usz_ws h2 5 1 (by decide) rfl rfl (by decide), usz_ws h2 6 2 (by decide) rfl rfl (by decide), ?_⟩, trivial⟩
  · rw [oneK]
    exact part [2, 1] [1] [0, 3, 1, 2, 1] h2
  · rw [oneK]
    exact part [2, 1, 1, 0, 3, 1, 2] [1] [] h2

theorem len_ok : (∀ e ∈ esP, e.2.2.length = e.2.1) ∧ ∀ e ∈ esA, e.2.2.length = e.2.1 := by
  have : ∀ (a : BitVec 64) (l : List Nat), (ent a l).2.2.length = (ent a l).2.1 := fun a l ↦ length_ws l
  constructor <;>
  · intro e he
    simp only [esP, esA, inP, inA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact this _ _

theorem tables_mem : pushTermsTable ∈ proveImageAll.tables ∧ accumulateTable ∈ proveImageAll.tables := by decide +kernel

theorem jumps_mem : (pushTermsJT, pushTermsArms) ∈ proveImageAll.jumps ∧ (accumulateFormJT, accumulateFormArms) ∈ proveImageAll.jumps := by decide +kernel

variable [Host] [End] {G C : Label → Nat} {σ : RtState} {rt : Runtime} {S : Nat}

omit [End] in
theorem ro_read (hF : HostFacts G C) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (hl : t.2.length = 16)
    {j : Label × List Label} (hj : j ∈ proveImageAll.jumps) : ∀ r ∈ [(addrOf t.1, 16), jumpTableRegion j.1 j.2], Read r := fun r hr ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have := read_tables hF (tb := [t]) (fun _ h ↦ by rwa [List.mem_singleton.mp h]) _ (List.mem_cons_self)
    have e : t.2.length = 16 := hl
    exact e ▸ this
  · exact read_jump hF hj

omit [Host] [End] in
/-- Entries in memory are kept by a memory that agrees on their places. -/
theorem holds_of {es : List Ent} {d' : DataMem} (hl : ∀ e ∈ es, e.2.2.length = e.2.1 ∧ e.2.1 < 2 ^ 64) (h : ∀ e ∈ es, HoldsAt d e.1 e.2.2)
    (hd : ∀ p, InRegions (regsOf es) p → d'.get? p = d.get? p) : ∀ e ∈ es, HoldsAt d' e.1 e.2.2 := fun e he i hi ↦ by
  obtain ⟨h1, h2⟩ := hl e he
  rw [hd _ ⟨_, List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he, ProverAsm.Runtime.inRange_add (by dsimp only; omega)⟩]
  exact h e he i hi

/-- **`push_terms`' premises.** -/
theorem push_at (hF : HostFacts G C) (H : Grown G C σ d (blocksAt bump0 [48])) (hi : rt.Inv σ d) (hd : ∀ e ∈ esP, HoldsAt d e.1 e.2.2)
    (hS : S ≤ 0xF0000) : PushTermsPre rt S σ cP 1 0 tP 1 0x10000520#64 1 (InRegions (regsOf inP)) (mP d) ∧ PushTermsFit cP tP := by
  have hs : StackAt (mP d) (S + 112 * cP.height) 0x20100000 0x20200008 := ⟨rfl, by
    rw [show cP.height = 1 from rfl]; omega, by decide, by decide⟩
  have hI : ∀ e ∈ inP, HoldsAt d e.1 e.2.2 := fun e he ↦ hd e (List.mem_append_left _ he)
  have get : ∀ {i : Nat} {e : Ent}, esP[i]? = some e → HoldsAt d e.1 e.2.2 := fun h ↦ hd _ (List.mem_of_getElem? h)
  have hw : HoldsAt d 0x20212000#64 ([1, 0, 0].flatMap w) := get (i := 2) rfl
  have hk : HoldsAt d 0x20213000#64 ([1, 0, 0].flatMap w) := get (i := 3) rfl
  have hv : HoldsAt d 0x20214000#64 ([1, 0x10000520, 1].flatMap w) := get (i := 4) rfl
  have ht : HoldsAt d 0x10000520#64 ([0, 0, 0, 1, 0, 0].flatMap w) := get (i := 5) rfl
  have hb : (0x10000520#64, 48) ∈ blocksAt bump0 [48] := by decide +kernel
  have hr : HeapRegs σ [(0x20214000#64, 24), (0x20212000#64, 24), (0x20213000#64, 24), (0x10000520#64, 48)] 0x20100000 0x20200008 := by
    refine H.regs hF (fun r hr ↦ ?_) (by unfold Apart; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨.inl (by decide), by decide⟩
    · exact ⟨.inl (by decide), by decide⟩
    · exact ⟨.inl (by decide), by decide⟩
    · exact ⟨.inr ⟨_, hb, Nat.le_refl _, Nat.le_refl _⟩, by decide⟩
  refine ⟨⟨.of (by decide : (0x20200008#64).toNat % 16 = 8) rfl, H.rtPre hF hi rfl hs, coordP hI, (show NoWrap 0x20210000#64 32 by unfold NoWrap; decide), fun d' h ↦ coordP (holds_of (fun e he ↦
      ⟨len_ok.1 e (List.mem_append_left _ he), ?_⟩) hI h), ?_, rfl, fun s h ↦ absurd h List.not_mem_nil, ⟨⟨1, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩,
      fun i h ↦ ?_⟩, ?_, .inr ((H.live _).2 (.inl hb)), ?_, (H.file hF).table _ tables_mem.1, (H.file hF).relJt (link_ok hF) jumps_mem.1,
      H.regionsRo hF hr (ro_read hF tables_mem.1 (by decide) jumps_mem.1) hs, fun p hp ↦ ?_⟩, by unfold PushTermsFit; decide⟩
  · simp only [inP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · rw [oneE]; exact hw
  · have := usz_ws hv 0 1 (by decide) rfl rfl (by decide)
    rwa [show (0x20214000#64 + BitVec.ofNat 64 (8 * 0)) = (0x20214000#64 : BitVec 64) from rfl] at this
  · exact usz_ws hv 1 0x10000520 (by decide) rfl rfl (by decide)
  · exact usz_ws hv 2 1 (by decide) rfl rfl (by decide)
  · obtain rfl : i = 0 := by have : tP.size = 1 := rfl; omega
    refine ⟨⟨usz_ws ht 0 0 (by decide) rfl rfl (by decide), usz_ws ht 1 0 (by decide) rfl rfl (by decide)⟩, ?_⟩
    show HoldsAt d _ (1 : E).toBytes
    rw [oneE]
    exact part [0, 0, 0] [1, 0, 0] [] ht
  · exact usz_ws hv 0 1 (by decide) rfl rfl (by decide)
  · rw [oneE]; exact hk
  · obtain ⟨r, hr, hq⟩ := hp
    have h1 : 0x20210000 ≤ p.toNat ∧ p.toNat < 0x20212000 := by
      simp only [regsOf, inP, ent, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := (NativeRustcX64.Sym.inRange_iff (by decide)).mp hq
        simp only [BitVec.toNat_ofNat, List.length_cons, List.length_nil] at this
        omega
      · have := (NativeRustcX64.Sym.inRange_iff (by decide)).mp hq
        simp only [BitVec.toNat_ofNat, List.length_cons, List.length_nil] at this
        omega
    have no : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 2 ^ 64 → b.toNat + n ≤ 0x20210000 ∨ 0x20212000 ≤ b.toNat → ¬ InRange b n p := fun b n h2 h3 h4 ↦ by
      have := (NativeRustcX64.Sym.inRange_iff h2).mp h4
      omega
    exact ⟨(H.calm_area hF ⟨by omega, by omega⟩).2.1, fun h ↦ by have := hs.inside h; omega, no 0x20214000#64 24 (by decide) (by decide), no 0x20213000#64 24 (by decide) (by decide), no _ _ (by decide) (by decide)⟩

/-- **`accumulate_form`'s premises.** -/
theorem accumulate_at (hF : HostFacts G C) (H : Grown G C σ d (blocksAt bump0 [40, 96])) (hi : rt.Inv σ d) (hd : ∀ e ∈ esA, HoldsAt d e.1 e.2.2)
    (hS : S ≤ 0xF0000) : AccumulatePre rt S σ cA 1 0 fA 0x10000520#64 1 (InRegions (regsOf inA)) (mA d) ∧ AccumulateFit (reg (mA d) .rdi) 0 cA fA := by
  have hs : StackAt (mA d) (S + 80 * coordHeight cA) 0x20100000 0x20200008 := ⟨rfl, by
    rw [show coordHeight cA = 1 from rfl]; omega, by decide, by decide⟩
  have hI : ∀ e ∈ inA, HoldsAt d e.1 e.2.2 := fun e he ↦ hd e (List.mem_append_left _ he)
  have get : ∀ {i : Nat} {e : Ent}, esA[i]? = some e → HoldsAt d e.1 e.2.2 := fun h ↦ hd _ (List.mem_of_getElem? h)
  have hw : HoldsAt d 0x20212000#64 ([1, 0, 0].flatMap w) := get (i := 2) rfl
  have hv : HoldsAt d 0x20214000#64 ([4, 0x10000560, 4, 1, 0x10000520, 1, 0, 0, 0].flatMap w) := get (i := 3) rfl
  have hp : HoldsAt d 0x10000520#64 ([1, 2, 1, 0, 0].flatMap w) := get (i := 4) rfl
  have hc : HoldsAt d 0x10000560#64 ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].flatMap w) := get (i := 5) rfl
  have hb : (0x10000520#64, 40) ∈ blocksAt bump0 [40, 96] ∧ (0x10000560#64, 96) ∈ blocksAt bump0 [40, 96] := by decide +kernel
  have hq : BitVec.ofNat 64 (wordOf (mA d).dmem (off (reg (mA d) .rcx) 8) 8) = 0x10000560#64 := by
    rw [show wordOf (mA d).dmem (off (reg (mA d) .rcx) 8) 8 = 0x10000560 from ProverAsm.Witness.LayoutBuild.wordOf_ws hv 1 _ (by decide) rfl rfl (by decide)]
  have hr : HeapRegs σ [(0x20214000#64, 72), (0x20212000#64, 24), (0x10000520#64, 40), (0x10000560#64, 96)] 0x20100000 0x20200008 := by
    refine H.regs hF (fun r hr ↦ ?_) (by unfold Apart; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨.inl (by decide), by decide⟩
    · exact ⟨.inl (by decide), by decide⟩
    · exact ⟨.inr ⟨_, hb.1, Nat.le_refl _, Nat.le_refl _⟩, by decide⟩
    · exact ⟨.inr ⟨_, hb.2, Nat.le_refl _, Nat.le_refl _⟩, by decide⟩
  unfold AccumulatePre
  rw [hq]
  refine ⟨⟨.of (by decide : (0x20200008#64).toNat % 16 = 8) rfl, H.rtPre hF hi rfl hs, coordA hI, fun d' h ↦ coordA (holds_of (fun e he ↦
      ⟨len_ok.2 e (List.mem_append_left _ he), ?_⟩) hI h), ?_, rfl, ⟨⟨0x10000560#64, ⟨4, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩, by unfold NoWrap; decide, ?_⟩,
      ⟨0x10000520#64, ⟨1, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩, by unfold NoWrap; decide, fun i h ↦ ?_⟩, ?_⟩, ?_, ?_, .inr ((H.live _).2 (.inl hb.1)), by decide,
      .inr ((H.live _).2 (.inl hb.2)), (H.file hF).table _ tables_mem.2, (H.file hF).relJt (link_ok hF) jumps_mem.2,
      H.regionsRo hF hr (ro_read hF tables_mem.2 (by decide) jumps_mem.2) hs, fun p hp ↦ ?_⟩, (show NoWrap 0x20210000#64 32 by unfold NoWrap; decide), fun c h ↦ ?_, by decide⟩
  · simp only [inA, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · rw [oneE]; exact hw
  · exact usz_ws hv 0 4 (by decide) rfl rfl (by decide)
  · exact usz_ws hv 1 0x10000560 (by decide) rfl rfl (by decide)
  · exact usz_ws hv 2 4 (by decide) rfl rfl (by decide)
  · show HoldsAt d _ ([(1 : E), 0, 0, 0].flatMap E.toBytes)
    rw [coefsE]; exact hc
  · exact usz_ws hv 3 1 (by decide) rfl rfl (by decide)
  · exact usz_ws hv 4 0x10000520 (by decide) rfl rfl (by decide)
  · exact usz_ws hv 5 1 (by decide) rfl rfl (by decide)
  · obtain rfl : i = 0 := by have : fA.prods.length = 1 := rfl; omega
    refine ⟨usz_ws hp 0 1 (by decide) rfl rfl (by decide), usz_ws hp 1 2 (by decide) rfl rfl (by decide), ?_⟩
    show HoldsAt d _ (1 : E).toBytes
    rw [oneE]
    exact part [1, 2] [1, 0, 0] [] hp
  · show HoldsAt d _ (0 : E).toBytes
    rw [zeroE]
    exact part [4, 0x10000560, 4, 1, 0x10000520, 1] [0, 0, 0] [] hv
  · exact usz_ws hv 4 0x10000520 (by decide) rfl rfl (by decide)
  · exact usz_ws hv 3 1 (by decide) rfl rfl (by decide)
  · obtain ⟨r, hr, hq⟩ := hp
    have h1 : 0x20210000 ≤ p.toNat ∧ p.toNat < 0x20212000 := by
      simp only [regsOf, inA, ent, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := (NativeRustcX64.Sym.inRange_iff (by decide)).mp hq
        simp only [BitVec.toNat_ofNat, List.length_cons, List.length_nil] at this
        omega
      · have := (NativeRustcX64.Sym.inRange_iff (by decide)).mp hq
        simp only [BitVec.toNat_ofNat, List.length_cons, List.length_nil] at this
        omega
    have no : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 2 ^ 64 → b.toNat + n ≤ 0x20210000 ∨ 0x20212000 ≤ b.toNat → ¬ InRange b n p := fun b n h2 h3 h4 ↦ by
      have := (NativeRustcX64.Sym.inRange_iff h2).mp h4
      omega
    exact ⟨(H.calm_area hF ⟨by omega, by omega⟩).2.1, fun h ↦ by have := hs.inside h; omega, no 0x20214000#64 72 (by decide) (by decide), no _ _ (by decide) (by decide), no _ _ (by decide) (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

/-- A state with the blocks `ns` and the entries `es`, for the model library that owns the hole. -/
theorem state_of (hF : HostFacts G C) {ns : List Nat} {es : List Ent} (h0 : ∀ n ∈ ns, 0 < n) (hn : nexts bump0 ns ≤ 0x1fffff00) (hl : ∀ e ∈ es, e.2.2.length = e.2.1)
    (hlay : LayOk (regsOf es)) (hp : ∀ r ∈ regsOf es, (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksAt bump0 ns, Within r b) :
    ∃ σ d, Grown G C σ d (blocksAt bump0 ns) ∧ ProverAsm.Witness.States.holeLib.Inv σ d ∧ ∀ e ∈ es, HoldsAt d e.1 e.2.2 := by
  obtain ⟨σ, d, H, hi, hd⟩ := grown hF (ns := ns) (es := es) h0 hn hl hlay fun e he ↦ hp _ (List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he)
  have hole : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  exact ⟨σ.addOwn InHole, d, H.addOwn hole, ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hole q hq)⟩, hd⟩

end

/-! ## On the host -/

public section

open ProverAsm.Witness.PlaceCells ProverAsm.Witness.ColdLib
open ProverAsm.Witness.States (holeLib)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises of `push_terms`' contract hold**, with a ready pool of two threads whose second worker is there. -/
theorem push_two : ∃ S σ c w pub ts k tp cap inputs m pool wp sc, holeLib.budget ≤ S ∧
    PushTermsPre holeLib S σ c w pub ts k tp cap inputs m ∧ PushTermsFit c ts ∧ 0 < c.height ∧ ts.size = cap ∧ 0 < cap ∧
    PoolReady σ 2 pool wp cellW sc m.dmem ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, H, hi, hd⟩ := state_of hostFacts2 (ns := [48]) (es := esP) (by decide) (by decide +kernel) len_ok.1 (by decide +kernel) (by simp only [Within]; decide +kernel)
  obtain ⟨h1, h2⟩ := push_at (S := 0xF0000) hostFacts2 H hi hd (Nat.le_refl _)
  have hr := H.ready hostFacts2 ProverAsm.Witness.ColdFill.threads2
  exact ⟨0xF0000, σ, cP, 1, 0, tP, 1, _, 1, _, mP d, pE, wE, _, by decide, h1, h2, by decide, rfl, by decide, hr,
    (hr.2.2.2.1 (Nat.le_refl _)).2.1 1 (by decide) (by decide)⟩

/-- **The premises of `accumulate_form`'s contract hold**, with a ready pool of two threads whose second worker is there. -/
theorem accumulate_two : ∃ S σ c w base f pp cap inputs m pool wp sc, holeLib.budget ≤ S ∧
    AccumulatePre holeLib S σ c w base f pp cap inputs m ∧ AccumulateFit (reg m .rdi) base c f ∧ 0 < coordHeight c ∧ f.prods.length = cap ∧ 0 < cap ∧
    PoolReady σ 2 pool wp cellW sc m.dmem ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, H, hi, hd⟩ := state_of hostFacts2 (ns := [40, 96]) (es := esA) (by decide) (by decide +kernel) len_ok.2 (by decide +kernel) (by simp only [Within]; decide +kernel)
  obtain ⟨h1, h2⟩ := accumulate_at (S := 0xF0000) hostFacts2 H hi hd (Nat.le_refl _)
  have hr := H.ready hostFacts2 ProverAsm.Witness.ColdFill.threads2
  exact ⟨0xF0000, σ, cA, 1, 0, fA, _, 1, _, mA d, pE, wE, _, by decide, h1, h2, by decide, rfl, by decide, hr,
    (hr.2.2.2.1 (Nat.le_refl _)).2.1 1 (by decide) (by decide)⟩

end

#guard_axioms push_two
#guard_axioms accumulate_two

end ProverAsm.Witness.LeafTwo
