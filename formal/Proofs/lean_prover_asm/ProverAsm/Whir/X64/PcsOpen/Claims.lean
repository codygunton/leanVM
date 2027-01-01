module

public import ProverAsm.Whir.X64.PcsOpen.Ladder
import ProverAsm.Contract.Commit.MerklePre
import all ProverAsm.Whir.X64.PcsOpen.Edges

/-!
# `pcs::open`: the block of the claims

From cut 123, where the ladder is built, to cut 169: the code checks that the ladder has as many levels as the array of the query counts has words, and calls `malloc` for the caller's claims and the
out-of-domain claim. With fewer than 512 of the caller's claims no size overflows, so a refused allocation is the only other end.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- **The configuration in the frame**, from the ladder's end on: the levels' rates and folds, in two blocks of `c` words. -/
structure Ladr [Kraken.Labels] (a : PcsOpenArgs) (g : Nat → BitVec 64) (c : Nat) : Prop where
  mu : g 21 = BitVec.ofNat 64 a.μ
  arr : g 23 = addrOf (slotOf a).1
  cnt : g 24 = BitVec.ofNat 64 (slotOf a).2.length
  al : (g 40).toNat % 8 = 0 ∧ (g 41).toNat % 8 = 0
  len : g 42 = BitVec.ofNat 64 (Whir.ladderShape a.μ a.ρ).length
  size : 0 < c ∧ c ≤ 8 ∧ (Whir.ladderShape a.μ a.ρ).length ≤ c
  caps : g 43 = BitVec.ofNat 64 c ∧ g 44 = BitVec.ofNat 64 c

/-- The two blocks. -/
def ladBlocks (g : Nat → BitVec 64) (c : Nat) : List (BitVec 64 × Nat) := [(g 40, 8 * c), (g 41, 8 * c)]

/-- Their content. -/
def ladText (a : PcsOpenArgs) (g : Nat → BitVec 64) : List (BitVec 64 × List UInt8) :=
  [(g 40, wordsLE ((Whir.ladderShape a.μ a.ρ).map (·.2))), (g 41, wordsLE ((Whir.ladderShape a.μ a.ρ).map (·.1)))]

/-- The out-of-domain claim's point: its capacity, its buffer, its length; and the claim's offset. -/
def OodG [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 47 = BitVec.ofNat 64 (wordOf m0.dmem (off a.committed proverDataBytes) 8) ∧ g 48 = a.zBuf ∧ g 49 = BitVec.ofNat 64 a.z.length ∧ g 50 = 0

/-- The facts at 169: `malloc`'s answer for the block of all claims. -/
def Q169 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c, Ladr a g c ∧ OodG a m0 g ∧ g 46 = BitVec.ofNat 64 (a.rest.length + 1) ∧
    (g 45 = 0 ∧ NullAt m0 k 169 d ∧ HeapAt rt S σ0 m0 [] (ladBlocks g c) (ladText a g) d ∨
      g 45 ≠ 0 ∧ (g 45).toNat % 8 = 0 ∧ HeapAt rt S σ0 m0 [] ((g 45, 56 * (a.rest.length + 1)) :: ladBlocks g c) (ladText a g) d)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k Sg : Nat} {Stp : MachineState → Prop}

/-- A word of the `Committed` at a cut is the entry's. -/
theorem com_word (hE : Entry rt S σ0 a m0) {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) {d : MachineData}
    (hH : HeapAt rt S σ0 m0 old new txt d) {o n : Nat} (ho8 : o + 8 ≤ committedBytes) (hu : UsizeAt m0.dmem (off a.committed o) n) : UsizeAt d.dmem (off a.committed o) n := by
  obtain ⟨⟨_, h⟩, -⟩ := hH
  obtain ⟨f1, f2, f3⟩ := read_facts hE (r := (a.committed, committedBytes)) List.mem_cons_self
  have hb : ∀ i < 8, InRange a.committed committedBytes (off a.committed o + BitVec.ofNat 64 i) := fun i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt (by omega)
  refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.of_eq hu fun i hi => h.mem ?_ ?_
  · rintro (h1 | h1 | ⟨b, hb', h1⟩)
    · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h1; exact f2 (o + i) (by omega) h1
    · have h2 := read_mapped hE (r := (a.committed, committedBytes)) List.mem_cons_self (o + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h2
      rw [Option.isNone_iff_eq_none.mp h1] at h2
      cases h2
    · rw [ho b hb'] at h1
      exact Fragment.not_apart f1.1 (hE.rtPre.2.2.1.2.2 _ hE.ood).2.1 (hb i hi) h1 f3
  · exact Fragment.not_scratchRet_of_offStack hE.rtPre.1 f1 (hb i hi)

/-- **From 123 to 169.** -/
theorem to_c169 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hStp : Names m0 k Stp) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c169 (Q169 k rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, ha0, ha1, hlen, c, h0, h8, hlc, h43, h44, hH⟩ := hA.p
  have hg8 : g 8 = BitVec.ofNat 64 a.rest.length := by
    rw [show g 8 = _ from hA.fixed.regs .r8, ← hE.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hg4 : g 4 = a.committed := (hA.fixed.regs .rsi).trans hE.rsi
  have hlt : ∀ x y : BitVec 64, (!CmpOp.eq.apply .W64 x y) = true → x ≠ y := fun x y h e => by subst e; simp [CmpOp.apply] at h
  have hcnt : g 24 = g 42 := by rw [hc.cnt, hlen, slot_length hE.adm]; rfl
  refine hA.walk hp w123 ⟨trivial, trivial, rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact absurd hcnt (hlt _ _ hcd.1)
  · have h : CmpOp.eq.apply .W64 (g 43) 18446744073709551615#64 = true := hcd.1
    rw [h43] at h
    have : ∀ c : Fin 9, CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.val) 18446744073709551615#64 = false := by decide +kernel
    exact absurd (h.symm.trans (this ⟨c, by omega⟩)) (by decide)
  · have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (56 * (a.rest.length + 1)) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rfl]
      show BinOp.mul.apply .W64 (BinOp.add.apply .W64 (g 8) 1#64) 56#64 = _
      rw [hg8]
      have : ∀ n : Fin 512, BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n.val) 1#64) 56#64 = BitVec.ofNat 64 (56 * (n.val + 1)) := by decide +kernel
      exact this ⟨_, hn⟩
    have hrn : (reg st1.data .rdi).toNat = 56 * (a.rest.length + 1) := by rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hb : BornIn c123 g (ladBlocks g c) := BornIn.nil rfl
    have hH1 : HeapAt rt S σ0 m0 [] (ladBlocks g c) (ladText a g) st1.data := by
      refine heap_leaf (lim := [dF]) hE hS (fun _ h => no_old h) hA hm (by decide +kernel) (rangeOk_of hA (by decide +kernel) hb (by decide +kernel)) hH fun t ht => .inl ⟨ht, fun i hi hq => ?_⟩
      have hx : ∃ b ∈ ladBlocks g c, InRange b.1 b.2 (t.1 + BitVec.ofNat 64 i) := by
        simp only [ladText, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · refine ⟨_, List.mem_cons_self, inRange_lt ?_⟩
          rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map] at hi; simp only; omega
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_lt ?_⟩
          rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map] at hi; simp only; omega
      obtain ⟨b, hb', hin⟩ := hx
      obtain ⟨⟨τ, hτ⟩, -⟩ := hH
      have hs := range_ok hE hS hA.fixed (rangeOk_of hA (by decide +kernel) (BornIn.nil (new := []) rfl) (by decide +kernel)) hq
      exact hτ.st_off (stOk hE fun _ h => no_old h) hb' hin (hs.resolve_right fun ⟨_, h, _⟩ => List.not_mem_nil h)
    have hb1 : (c123.envAt k g st.data).base 1 = a.committed := by
      rw [Env.base_eq (n := 240) (show (c123.envAt k g st.data).regions[1]? = some (g 4, 240) from rfl), hg4]
    have hco := hE.com.2.2.1
    obtain ⟨⟨⟨cap, z0, z8, z16, -⟩, -⟩, z24, -⟩ := hco
    have ld : ∀ {o n : Nat}, o + 8 ≤ 240 → UsizeAt m0.dmem (off a.committed o) n → (c123.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 n := fun ho hu =>
      load_usize hb1 (com_word hE (fun _ h => no_old h) hH ho hu)
    have e47 := ld (o := 168) (by decide) z0
    have e48 := ld (o := 176) (by decide) (by have h := z8; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h)
    have e49 := ld (o := 184) (by decide) (by have h := z16; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h)
    have e50 := ld (o := 192) (by decide) (by have h := z24; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h)
    refine (malloc_call (Stp := Stp) (P' := Q169 k rt S σ0 a m0) hmal hStp hSg hE (fun _ h => no_old h) hA hm hpc rfl e169 (by decide +kernel) hH1 hb
      (by rw [hrn]; omega) fun d2 h => ⟨fresh2_none (by decide), (fun q hq => by cases hq),
        c, ⟨hc.mu, hc.arr, hc.cnt, ⟨ha0, ha1⟩, hlen, ⟨h0, h8, hlc⟩, h43, h44⟩, ⟨?_, ?_, e49, e50⟩, ?_, ?_⟩).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
    · show (c123.envAt k g st.data).load 1 168 8 = _
      rw [e47, ProverAsm.Contract.Commit.Merkle.wordOf_of_usizeAt z0]
    · show (c123.envAt k g st.data).load 1 176 8 = _
      rw [e48, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show BinOp.add.apply .W64 (g 8) 1#64 = _
      rw [hg8, add64, ← BitVec.ofNat_add]
    · rw [hrn] at h
      exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2 3 (by decide) (by omega), h3⟩
  · have h : (CmpOp.ult.apply .W64 (g 8) 164703072086692424#64 || CmpOp.eq.apply .W64 (g 8) 164703072086692424#64) = false := hcd.1
    rw [hg8] at h
    have : ∀ n : Fin 512, (CmpOp.ult.apply .W64 (BitVec.ofNat 64 n.val) 164703072086692424#64 || CmpOp.eq.apply .W64 (BitVec.ofNat 64 n.val) 164703072086692424#64) = true := by decide +kernel
    exact absurd (h.symm.trans (this ⟨_, hn⟩)) (by decide)

end
end
end ProverAsm.Whir.X64.PcsOpen
