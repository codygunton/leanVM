import ProverAsm.Wave0.Host
import ProverAsm.Wave0.Segments
import ProverAsm.Wave0.Exports
import ProverAsm.Runtime.TlsAccess
import Elf.X64.Linear
import Elf.X64.Sym.Bytes

/-!
# P.03: the thread-local pair

`TlsPairCorrespondence` from P.02's facts and the model's library contract (`TlsGetAddrSpec`, `PltJmp`, both conjuncts
of `Contracts`). `relaxed_meets_access`: the state after the relaxed instruction meets the whole postcondition that
`TlsAccessSpec` gives, so a proof of the code after the pair that uses only that postcondition also covers it.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustcX64.Sym
open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement.X64 Wave0.Host

/-! ## The load bias -/

theorem modelAddr_toNat {bias : Nat} (hb : bias < 2 ^ 64) (x : BitVec 64) :
    modelAddr bias x.toNat = (x - BitVec.ofNat 64 bias).toNat := by
  unfold modelAddr
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have := x.isLt
  congr 1
  omega

theorem model_eq {bias : Nat} (hb : bias < 2 ^ 64) (x : BitVec 64) :
    BitVec.ofNat 64 (modelAddr bias x.toNat) = x - BitVec.ofNat 64 bias := by
  rw [modelAddr_toNat hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The size of a pair on the accepted host -/

theorem prog_pair [_root_.Host] {k : Nat} {ld : Label} (h : PinnedTlsPair k ld) :
    (_root_.Host.prog.drop k).take 2 = tlsPair ld := by
  obtain ⟨f, -, base, j, hP, rfl, hj⟩ := h
  obtain ⟨t, ht⟩ := hP.1
  obtain ⟨h1, h2, -, -⟩ := pair_get hj
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact hj

theorem ofNat_add12 (a : Nat) : Int64.ofNat (a + 12) = Int64.ofNat a + 12 := by
  apply Int64.toBitVec_inj.mp
  change BitVec.ofNat 64 (a + 12) = BitVec.ofNat 64 a + BitVec.ofNat 64 12
  rw [← BitVec.ofNat_add]

/-- **Each pinned pair takes 12 bytes**, from acceptance and the relaxed bytes at the pair (two conjuncts of `P02`). -/
theorem pair_next {bs : ByteArray} {lay : X64ElfLayout} (hok : verifyX64Elf pinnedSpec bs lay = .ok ())
    {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt pinnedSpec X = true) {elf : File}
    (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    ∀ k ld, PinnedTlsPair k ld →
      (∃ bytes, elf.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧
        NativeRustc.Binary.X64.x64RelaxedTlsAt bytes 0 = true) →
      _root_.Host.addrOf (k + 2) = _root_.Host.addrOf k + 12 := by
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro k ld hk hb
  obtain ⟨f, hf, base, j, hP, rfl, hj⟩ := hk
  obtain ⟨bytes, hsl, hrel⟩ := hb
  obtain ⟨x, rest, he⟩ := head_label hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨k0, hP0, haddr⟩ := X64ElfLayout.structuralOkExt_addrOf pinnedSpec lay X hX hi
  obtain ⟨h1, h2, -, -⟩ := pair_get hj
  have hbase : base = k0 := by
    have a := hP.2 0 (by omega)
    have b := hP0.2 0 (by omega)
    have e0 : (pinnedSpec.codeFns[i].2)[0]'(by omega) = .label pinnedSpec.codeFns[i].1 := by
      simp only [he, List.getElem_cons_zero]
    rw [e0] at a b
    exact Option.some.inj (a.symm.trans b)
  subst hbase
  obtain ⟨elf', hp', hd, hcode⟩ := verify_code hok
  obtain rfl : elf = elf' := Except.ok.inj (hp.symm.trans hp')
  obtain ⟨slice, lk, hs, hm⟩ := hcode i hi
  have hle := matchX64Program_pair_le hm hj
  obtain ⟨hsz, p, hpm, p1, p2, -⟩ := slice_segment hs
  have hbd := loadSegment_bounds hd hpm
  rw [hsz] at hle
  have ha := haddr j (by omega)
  have hv : (_root_.Host.addrOf (base + j)).toBitVec.toNat =
      lay.codeAddrs.getD i 0 + codeOffset pinnedSpec.codeFns[i].2 (lay.instrSizes.getD i []) j := by
    rw [ha]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hv] at hsl
  obtain ⟨r0, r1⟩ := starts_of_relaxed hrel
  have hst : Starts6666 slice (codeOffset pinnedSpec.codeFns[i].2 (lay.instrSizes.getD i []) j) := by
    generalize lay.codeAddrs.getD i 0 = V at *
    generalize codeOffset pinnedSpec.codeFns[i].2 (lay.instrSizes.getD i []) j = o at *
    have e0 := slice_agree hd hs hsl (x := V + o) (by omega) (by omega) (by omega) (by omega)
    have e1 := slice_agree hd hs hsl (x := V + o + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show V + o - V = o by omega, show V + o - (V + o) = 0 by omega] at e0
    rw [show V + o + 1 - V = o + 1 by omega, show V + o + 1 - (V + o) = 0 + 1 by omega] at e1
    exact ⟨e0.trans r0, e1.trans r1⟩
  rw [Nat.add_assoc, haddr (j + 2) (by omega), ha, matchX64Program_pair hm hj hst, ← Nat.add_assoc]
  exact ofNat_add12 _

/-! ## The correspondence -/

/-- **`TlsPairCorrespondence` from the model's library contract**, a bias below `2 ^ 64` and the pairs' size. -/
theorem tlsPairCorrespondence_of [_root_.Host] {bias S : Nat} {rt : Runtime} {tp : BitVec 64} (hb : bias < 2 ^ 64)
    (htls : TlsGetAddrSpec rt S (BitVec.ofNat 64 (modelAddr bias tp.toNat))) (hplt : PltJmp "__tls_get_addr")
    (hnext : ∀ k ld, PinnedTlsPair k ld → _root_.Host.addrOf (k + 2) = _root_.Host.addrOf k + 12) :
    TlsPairCorrespondence bias S rt tp := by
  intro k ld hk
  have hA := tlsAccesses_of_call htls hplt k ld (prog_pair hk)
  refine ⟨hA, ?_⟩
  intro b a hpc hr σ m hpre hdf hidx hoff hrsp hdf'
  obtain ⟨-, hapc, hadata⟩ := hr
  refine (hA σ m hpre hdf hidx hoff).mono ?_
  rintro st ⟨h1, h2, h3, -, -, h6⟩
  have hrax : reg st.data .rax = BitVec.ofNat 64 (modelAddr bias tp.toNat) := (BitVec.add_left_inj _).mp (h6 ld)
  have ha : reg a.data .rax = tp := by
    rw [hadata]
    exact (get64_set64_self _ _ _ : (b.data.regs.set64 .rax tp).get64 .rax = tp)
  have hs : rspOf a.data = rspOf b.data := by
    rw [hadata]
    exact (get64_set64_ne _ _ (by decide) : (b.data.regs.set64 .rax tp).get64 .rsp = b.data.regs.get64 .rsp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hnext k ld hk, hapc, modelAddr_toNat hb, Int64.toBitVec_add, Int64.toBitVec_add]
    rw [modelAddr_toNat hb] at hpc
    rw [← BitVec.toNat_inj.mp hpc]
    congr 1
    generalize b.pc.toBitVec = x
    generalize BitVec.ofNat 64 bias = y
    generalize (12 : Int64).toBitVec = z
    bv_omega
  · rw [hrax, ha, model_eq hb, modelAddr_toNat hb]
  · rw [h2, hs]
    exact hrsp
  · rw [h3, hadata]
    exact hdf.symm.trans hdf'

/-- **`TlsPairCorrespondence` from `P02`** and the model's library contract. -/
theorem tlsPairCorrespondence_of_P02 {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} (h : P02 bs lay calls X hX)
    {bias S : Nat} {rt : Runtime} {tp : BitVec 64} (hb : bias < 2 ^ 64) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    TlsGetAddrSpec rt S (BitVec.ofNat 64 (modelAddr bias tp.toNat)) → PltJmp "__tls_get_addr" →
      TlsPairCorrespondence bias S rt tp := by
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro htls hplt
  obtain ⟨-, -, hok, -, -, elf, hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrel, -, -⟩ := h
  exact tlsPairCorrespondence_of hb htls hplt fun k ld hk => pair_next hok hX hp k ld hk (hrel k ld hk)

/-- The same, with both premises from the runtime's contracts and the bias from the linked instance. -/
theorem tlsPairCorrespondence_of_contracts {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} (h : P02 bs lay calls X hX)
    {bias S off : Nat} {rt : Runtime} {tp cell : BitVec 64} {loaded : Label → Option Nat}
    (hi : LinkedRuntimeInstance bs lay X hX bias loaded) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Contracts rt S (BitVec.ofNat 64 (modelAddr bias tp.toNat)) cell off → TlsPairCorrespondence bias S rt tp := by
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := hc
  obtain ⟨-, -, -, -, -, hB, -⟩ := hi
  exact tlsPairCorrespondence_of_P02 h hB.2.2.1 htls hplt

/-! ## What the statement does not exclude -/

/-- A runtime whose invariant never holds. -/
def noRuntime : Runtime := ⟨fun _ _ => False, fun _ _ _ h _ => h⟩

/-- **Vacuity in `rt`**: with a runtime that no state meets, the correspondence holds on every host. -/
theorem tlsPairCorrespondence_noRuntime [_root_.Host] (bias S : Nat) (tp : BitVec 64) :
    TlsPairCorrespondence bias S noRuntime tp :=
  fun _ _ _ => ⟨fun _ _ hpre => hpre.2.1.elim, fun _ _ _ _ _ _ hpre => hpre.2.1.elim⟩

/-- **`P03` does not use its runtime**: if it holds with `rt`, it holds with the runtime that no state meets. So its
`TlsPairCorrespondence` says nothing of the runtime that the entry theorems take. -/
theorem P03_noRuntime {e : Entry} {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat}
    {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : P03 e bs lay calls X hX run S n rt σ L M Lv R buf cap) :
    P03 e bs lay calls X hX run S n noRuntime σ L M Lv R buf cap := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, -, r⟩ := h
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    tlsPairCorrespondence_noRuntime _ _ _, r⟩

/-- **Vacuity in `S`**: no stack has `2 ^ 64` bytes below RSP. -/
theorem tlsPairCorrespondence_hugeStack [_root_.Host] (bias : Nat) {S : Nat} (hS : 2 ^ 64 ≤ S + 8) (rt : Runtime)
    (tp : BitVec 64) : TlsPairCorrespondence bias S rt tp := by
  have key : ∀ {σ m}, ¬ RtPre rt (S + 8) σ m := fun {σ m} h => by
    have h1 := h.1.1
    have := (rspOf m).isLt
    omega
  exact fun _ _ _ => ⟨fun _ _ hpre => (key hpre).elim, fun _ _ _ _ _ _ hpre => (key hpre).elim⟩

/-! ## The state after the relaxed instruction meets the pair's whole postcondition -/

/-- **The relaxed instruction refines the pair's contract**: writing the thread's block to RAX, and nothing else, gives
a state that meets every clause of `TlsAccessSpec`'s postcondition but the address. So the caller-saved registers, the
flags and the 8 bytes that the model's call pushes need no comparison where the code after the pair is proved from that
postcondition alone. -/
theorem relaxed_meets_access [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}
    (tb : BitVec 64) (hpre : RtPre rt S σ m) (hdf : m.df = false) :
    let m' : MachineData := { m with regs := m.regs.set64 .rax tb }
    rspOf m' = rspOf m ∧ m'.df = false ∧
      (∃ σ', RtPost rt S σ σ' (fun _ => False) m m' ∧ σ'.live = σ.live) ∧ HoleKept m m' ∧
      ∀ d, reg m' .rax + tlsOff d = tb + tlsOff d := by
  obtain ⟨-, hinv, hla, -, hgs, -⟩ := hpre
  refine ⟨(get64_set64_ne _ _ (by decide) : (m.regs.set64 .rax tb).get64 .rsp = m.regs.get64 .rsp), hdf, ⟨σ, ⟨⟨fun r hr => ?_, fun _ h => h⟩, hinv, hla, fun _ _ => rfl,
    fun _ h => .inl h, hgs⟩, rfl⟩, fun _ _ h => h, fun d => ?_⟩
  · exact get64_set64_ne _ _ (fun h => by subst h; exact absurd hr (by decide))
  · exact congrArg (· + tlsOff d) (get64_set64_self _ _ _ : (m.regs.set64 .rax tb).get64 .rax = tb)

end Wave0.LoadBind
