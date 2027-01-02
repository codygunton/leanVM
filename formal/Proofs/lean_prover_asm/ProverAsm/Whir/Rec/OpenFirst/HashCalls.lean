module

public import ProverAsm.Whir.Rec.Kit.Plain
public import ProverAsm.Whir.Rec.OpenFirst.Mid8
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Contract.Whir.RecImage
import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Whir.Rec.OpenFirst.Calls
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Slot
import ProverAsm.Commit.X64.Merkle.Facts
import ProverAsm.Commit.X64.Merkle.EdgeA
import ProverAsm.Commit.X64.Digests
import ProverAsm.Runtime.X64.GotSlots
import ProverAsm.Heavy

/-!
# The openings of level 0: the calls that hash

- `Lend`: a part of the frame or of a held block, handed to a callee with `n` bytes of stack. `fr_lend`, `own_lend`: how a cut gives it.
- `hash_env`: what the three Keccak functions ask of the stack, the library, the tables and the GOT slots.
- `keccak_call`, `leaf_call`, `many_call`: the calls of `keccak_f`, `LeafHasher::hash` and `hash_many_from_state_uninit`, each with the cut after it.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.Whir.X64 (recTables calleeTables)
open ProverAsm.Statement.Keccak ProverAsm.Statement.Transcript
open ProverAsm.Contract.Commit.Merkle (absorbTables zeroStateTable)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

@[expose] public section

/-- **A region that the body hands to a callee** with `n` bytes of stack: data memory that the body may write, off the callee's stack. -/
structure Lend (S : Nat) (ps : BitVec 64) (own : List (BitVec 64 × Nat)) (m0 m : MachineData) (n : Nat) (r : BitVec 64 × Nat) : Prop where
  wrap : NoWrap r.1 r.2
  map : Mapped m.dmem r.1 r.2
  mine : ∀ q, InRange r.1 r.2 q → Mine S ps own m0 q ∧ ¬ scratchRet m n q
  pos : 0 < r.2

end

public section

theorem absorbTables_sub {t : Label × List UInt8} (ht : t ∈ absorbTables) : t ∈ recTables ++ calleeTables :=
  ProverAsm.Whir.Rec.OpenLater.openTables_sub (by unfold ProverX64V3Clmul.Whir.Open.openTables; exact List.mem_append_right _ ht)

theorem absorbTables_pos : ∀ t ∈ absorbTables, 0 < t.2.length := fun t ht ↦
  ProverAsm.Whir.Rec.OpenLater.openTables_pos t (by unfold ProverX64V3Clmul.Whir.Open.openTables; exact List.mem_append_right _ ht)

section
variable [Host] {rt : Runtime} {S n : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- A part of the frame. -/
theorem fr_lend {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines own m) (hn : n + (recFrame + 8) ≤ S) {o c : Nat} (ho : o + c + 48 ≤ recFrame) (h0 : 0 < c) : Lend S ps own m0 m n (fr m0 o, c) := by
  obtain ⟨h1, h2, h3⟩ := fr_lent H hA h hn ho
  exact ⟨h1, h2, fun q hq ↦ ⟨(h3 q hq).1, (h3 q hq).2.1⟩, h0⟩

/-- A part of a held block. -/
theorem own_lend {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines own m) (hn : n + (recFrame + 8) ≤ S) {b : BitVec 64 × Nat} (hb : b ∈ own) {o c : Nat} (hc : o + c ≤ b.2) (h0 : 0 < c) :
    Lend S ps own m0 m n (b.1 + BitVec.ofNat 64 o, c) := by
  obtain ⟨h1, h2, -, -, h5⟩ := part_ok h hb hc h0
  exact ⟨h2, h1, fun q hq ↦ ⟨.inr (.inr ⟨b, hb, h5 q hq⟩), fun hx ↦ h.own_stk H hb (h5 q hq) (stk_ret H (h.callee_ret H (by omega) hn hx))⟩, h0⟩

theorem Lend.buf {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines own m) (hn : n + (recFrame + 8) ≤ S) (hr : Lend S ps own m0 m n r) : BufAt m n r.1 r.2 :=
  plain_buf H h hn hr.pos hr.map hr.wrap fun q hq ↦ (hr.mine q hq).2

/-- **What the hashing functions ask**, the output in `r`. -/
theorem hash_env (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (hn : n + (recFrame + 8) ≤ S) (hr : Lend S a.ps own m0 m n r) :
    StackOk m n ∧ DataRule rt (fun p ↦ scratchRet m n p ∨ InRange r.1 r.2 p) m ∧ TablesAt m n absorbTables ∧ ApartTables r.1 r.2 absorbTables ∧ GotAt m n [r] ["memset", "memcpy"] ∧ GotAt m n [r] ["memcpy"] := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have RO : RoAt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 (tableRegions absorbTables) := (ro_of hE hI).sub fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, absorbTables_sub ht, rfl⟩))
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  have hL : Lent S n a.ps own m0 m [r] := fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨hr.wrap, hr.mine⟩
  obtain ⟨p1, p2, p3, p4⟩ := plain_pre H h (by decide) (by omega) hn (W := InRange r.1 r.2) fun q hq ↦ (hr.mine q hq).1
  have hga : ∀ x ∈ [r], NoWrap x.1 x.2 ∧ 0 < x.2 ∧ GotApart x.1 x.2 := fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨hr.wrap, hr.pos, fun l hl i hi hin ↦ (hL.now H h (by omega) ⟨_, hx, hin⟩).2.2.2.2.2 l hl i hi rfl⟩
  have g2 := (RtPre.gotAt p4 (syms := ["memcpy", "memset"]) (by decide) hga).1
  refine ⟨p1, p3, RO.tablesAt H h (by omega) hn fun t ht ↦ htab t (absorbTables_sub ht), fun t ht ↦ ?_, ⟨fun l hl ↦ g2.1 l (by simp at hl ⊢; exact hl.symm), ?_⟩, (RtPre.gotAt p4 (syms := ["memcpy"]) (by decide) hga).1⟩
  · have hm : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions absorbTables := List.mem_map.mpr ⟨t, ht, rfl⟩
    exact Fragment.apart_of_disjoint hr.pos (absorbTables_pos t ht) hr.wrap (RO.off _ hm).1.1 fun q h1 h2 ↦ hL.ro H h RO ⟨r, List.mem_singleton_self _, h1⟩ ⟨_, hm, h2⟩
  · have := (List.pairwise_pair.mp g2.2)
    exact List.pairwise_pair.mpr this.symm

/-- The bytes of a state read back. -/
theorem state_lanes {d : DataMem} {p : BitVec 64} {s : KeccakState} (h : BytesAt d p (lanesBytes s)) : lanesOf (bytesOf d p 200) = s := by
  have := ProverAsm.Commit.X64.bytesOf_of_bytesAt h
  rw [show (lanesBytes s).length = 200 from NativeProver.Transcript.length_lanesBytes s] at this
  rw [this]
  exact ProverAsm.Commit.X64.Merkle.lanesOf_lanesBytes s

variable (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
  (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st.data)
include hE hI htb h

/-- **A call of `keccak_f`** on the state in the frame at `o`. -/
theorem keccak_call (hkf : KeccakFSpec) (hn : ProverAsm.Statement.Keccak.keccakFStack + (recFrame + 8) ≤ S) {o : Nat} (ho : o + 200 + 48 ≤ recFrame) {s : KeccakState} (hpc : st.pc = Kraken.label! keccakFSym) (hr : Reaches s0 st)
    (hdi : reg st.data .rdi = fr m0 o) (hs : BytesAt st.data.dmem (fr m0 o) (lanesBytes s))
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st'.data →
      FrSame m0 recFrame (recFrame + 8 + 8) [(o, o + 200)] st.data.dmem st'.data.dmem → OwnSame ((a.ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → BytesAt st'.data.dmem (fr m0 o) (lanesBytes (keccakF1600 s)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨N, hN⟩ : ∃ N, N = ProverAsm.Statement.Keccak.keccakFStack := ⟨_, rfl⟩
  rw [← hN] at hn
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have hL := fr_lend H hA h hn ho (c := 200) (by decide)
  have f3 := (fr_lent H hA h hn ho).2.2
  obtain ⟨e1, e2, e3, e4, -, -⟩ := hash_env hE hI htb h hn hL
  have hsub : ∀ t ∈ keccakFTables, t ∈ absorbTables := by decide +kernel
  refine spec_step hkf hpc (by
    unfold ProverAsm.Statement.Keccak.KeccakFPre
    simp only [hdi, ← hN]
    exact ⟨e2.1.2, e1, fun t ht ↦ e3 t (hsub t ht), hL.buf H h hn, fun t ht ↦ e4 t (hsub t ht)⟩) hr fun st' hpc' hsp' ⟨hb, ⟨hso, hsv⟩, hdf⟩ hr' ↦ ?_
  rw [hdi] at hb hso
  rw [← hN] at hso
  rw [state_lanes hs] at hb
  have e := fun {i} (hi : i < recFrame + 8 + 8) ↦ H.slot_nat hA.wrap (F := recFrame) (by omega) hi
  obtain ⟨k1, k2, k3, k4⟩ := plain_back (own' := own) (L := [(o, o + 200)]) (W := InRange (fr m0 o) 200) H h hA (by omega) hn hsp' hdf hso hsv (fun q hq ↦ (hL.mine q hq).1) (fun i hi hx ↦ by
    rw [inRange_iff hL.wrap] at hx
    have e1 : (fr m0 o).toNat = _ := e (i := o) (by omega)
    rw [e hi, e1] at hx
    exact ⟨_, List.mem_singleton_self _, by simp only; omega⟩) (fun q hq hx ↦ H.stk_blocks (f3 q hx).2.2 ⟨_, List.mem_cons_self, hq⟩) fun b hb ↦ ⟨hb, fun q hq hx ↦ h.own_stk H hb hq (f3 q hx).2.2⟩
  exact cont st' hpc' k1 k2 k3 k4 hb hr'

/-- What stays after a call that writes `c` bytes at `o` of the held block `b`. -/
private theorem own_back (hn : n + (recFrame + 8) ≤ S) {b : BitVec 64 × Nat} (hb : b ∈ own) {o c : Nat} (hc : o + c ≤ b.2) (h0 : 0 < c) {m' : MachineData} (hsp : rspOf m' = rspOf st.data + 8#64) (hdf : m'.df = false)
    (hs : SameOutside st.data.dmem m'.dmem fun q ↦ InRange (b.1 + BitVec.ofNat 64 o) c q ∨ scratch st.data n q) (hsv : Saved st.data m') :
    CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m' ∧ FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem m'.dmem ∧
      (∀ x ∈ (a.ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ InRange (b.1 + BitVec.ofNat 64 o) c q → m'.dmem.get? q = st.data.dmem.get? q) ∧ ∀ r, calleeSaved r = true → reg m' r = reg st.data r := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have hL := own_lend H h hn hb hc h0
  obtain ⟨-, -, -, -, h5⟩ := part_ok h hb hc h0
  obtain ⟨k1, k2, -, k4⟩ := plain_back (own' := []) (L := []) (W := InRange (b.1 + BitVec.ofNat 64 o) c) H h hA (by omega) hn hsp hdf hs hsv (fun q hq ↦ (hL.mine q hq).1) (fun i hi hx ↦ by
    obtain ⟨hst, -, -⟩ := slot_cases H hA (F := recFrame) (by omega) hi
    exact ((h.own_src hb (h5 _ hx)).elim hst.1 fun ⟨r, hr', hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr', hin⟩).elim) (fun q hq hx ↦ h.own_ps H hb (h5 q hx) hq) fun _ hb ↦ absurd hb List.not_mem_nil
  refine ⟨k1, k2, fun x hx q hq hn' ↦ hs q fun hw ↦ hw.elim hn' fun hw ↦ ?_, k4⟩
  have hw : scratchRet m0 S q := H.stkR.mpr (by
    have h1 := (h.callee_stk H hn).mp hw
    have h2 := H.rsp
    omega)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact H.stk_blocks hw ⟨_, List.mem_cons_self, hq⟩
  · exact h.own_stk H hx hq hw

/-- **A call of `LeafHasher::hash`**: the hasher at `fr 3136`, `cnt` rows of `rb` bytes at the start of the held block `b'`, the digests to the start of `b`. -/
theorem leaf_call {Sk : Nat} (hlh : LeafHashSpec rt Sk) (hn : leafHashStack Sk + (recFrame + 8) ≤ S) (hpc : st.pc = Kraken.label! leafHashSym) (hr : Reaches s0 st) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own)
    (hne : b ≠ b') {cnt rb image : Nat} {staged : Bool} {s : KeccakState} (hdi : reg st.data .rdi = fr m0 3136) (hsi : reg st.data .rsi = b'.1) (hdx : (reg st.data .rdx).toNat = cnt * rb) (hcx : reg st.data .rcx = b.1)
    (hr8 : (reg st.data .r8).toNat = cnt) (h0 : 0 < cnt) (hrb : 0 < rb) (hrb' : rb ≤ 512) (him : 0 < image ∧ image ≤ 512) (hc : 32 * cnt ≤ b.2) (hc' : cnt * rb ≤ b'.2) (hcs : cnt < 2 ^ 32)
    (hh : LeafHasherAt st.data.dmem (fr m0 3136) staged rb image) (hs : BytesAt st.data.dmem (leafStateAddr (fr m0 3136) staged) (lanesBytes s))
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st'.data →
      FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st'.data.dmem →
      (∀ x ∈ (a.ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ InRange b.1 (32 * cnt) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → BytesAt st'.data.dmem b.1 (leafDigests staged rb image s (bytesOf st.data.dmem b'.1 (cnt * rb)) cnt) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have z : ∀ p : BitVec 64, p + BitVec.ofNat 64 0 = p := fun p ↦ BitVec.add_zero p
  have hprod : 0 < cnt * rb := Nat.mul_pos h0 hrb
  have hprod' : cnt * rb ≤ cnt * 512 := Nat.mul_le_mul_left _ hrb'
  have hO := own_lend H h hn hb (o := 0) (c := 32 * cnt) (by omega) (by omega)
  have hI' := own_lend H h hn hb' (o := 0) (c := cnt * rb) (by omega) hprod
  have hF := fr_lend H hA h hn (o := 3136) (c := 224) (by decide) (by decide)
  have f3 := (fr_lent H hA h hn (o := 3136) (n := 224) (by decide)).2.2
  have ha := parts_apart h hb hb' hne (o := 0) (n := 32 * cnt) (o' := 0) (n' := cnt * rb) (by omega) (by omega) (by omega) hprod
  rw [z, z] at ha
  rw [z] at hO hI'
  obtain ⟨-, -, -, -, h5⟩ := part_ok h hb (o := 0) (n := 32 * cnt) (by omega) (by omega)
  rw [z] at h5
  have ha2 : Apart b.1 (32 * cnt) (fr m0 3136) 224 := Fragment.apart_of_disjoint (by omega) (by decide) hO.wrap hF.wrap fun q h1 h2 ↦ h.own_stk H hb (h5 q h1) (f3 q h2).2.2
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := hash_env hE hI htb h hn hO
  have hsub : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht ↦ List.mem_cons_of_mem _ ht
  refine spec_step hlh hpc ?_ hr fun st' hpc' hsp' ⟨hd, ⟨hso, hsv⟩, hdf⟩ hr' ↦ ?_
  · unfold LeafHashPre
    simp only [hdi, hsi, hdx, hcx, hr8]
    exact ⟨e2, e1, fun t ht ↦ e3 t (hsub t ht), ⟨staged, rb, image, hh, fun _ ↦ ⟨him.1, Nat.le_trans him.2 (by decide), hrb, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hrb') (by decide)⟩, rfl⟩, by omega, by omega, hF.buf H h hn,
      hI'.buf H h hn, hO.buf H h hn, ha2, ha, fun t ht ↦ e4 t (hsub t ht), e5⟩
  · have hd := hd staged rb image (hdi ▸ hh)
    rw [hdi, hsi, hdx, hcx, hr8, state_lanes hs] at hd
    simp only [hcx, hr8] at hso
    obtain ⟨k1, k2, k3, k4⟩ := own_back hE hI htb h hn hb (o := 0) (c := 32 * cnt) (by omega) (by omega) hsp' hdf (by rw [z]; exact hso) hsv
    rw [z] at k3
    exact cont st' hpc' k1 k2 k3 k4 hd hr'

/-- **A call of `hash_many_from_state_uninit`** from the zero state: `2 * cnt` digests at `o` of the held block `b` are hashed in pairs to `o'` of the same block. -/
theorem many_call {Sk : Nat} (hhm : HashManySpec rt Sk) (hn : hashManyStack Sk + (recFrame + 8) ≤ S) (hpc : st.pc = Kraken.label! hashManySym) (hr : Reaches s0 st) {b : BitVec 64 × Nat} (hb : b ∈ own) {o o' cnt : Nat}
    (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 o) (hsi : (reg st.data .rsi).toNat = 64 * cnt) (hdx : (reg st.data .rdx).toNat = 64) (hcx : reg st.data .rcx = (Kraken.label! zeroStateTable.1).toBitVec)
    (hr8 : reg st.data .r8 = b.1 + BitVec.ofNat 64 o') (hr9 : (reg st.data .r9).toNat = 32 * cnt) (h0 : 0 < cnt) (hoo : o + 64 * cnt ≤ o') (hc : o' + 32 * cnt ≤ b.2) (hcs : cnt < 2 ^ 32)
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st'.data →
      FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st'.data.dmem →
      (∀ x ∈ (a.ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ InRange (b.1 + BitVec.ofNat 64 o') (32 * cnt) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      BytesAt st'.data.dmem (b.1 + BitVec.ofNat 64 o') (hashMany (bytesOf st.data.dmem (b.1 + BitVec.ofNat 64 o) (64 * cnt)) 64 (Vector.replicate 25 0) cnt) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hO := own_lend H h hn hb (o := o') (c := 32 * cnt) hc (by omega)
  have hI' := own_lend H h hn hb (o := o) (c := 64 * cnt) (by omega) (by omega)
  have p1 := part_ok h hb (o := o') (n := 32 * cnt) hc (by omega)
  have p2 := part_ok h hb (o := o) (n := 64 * cnt) (by omega) (by omega)
  have ha : Apart (b.1 + BitVec.ofNat 64 o') (32 * cnt) (b.1 + BitVec.ofNat 64 o) (64 * cnt) := .inr (by rw [p1.2.2.1, p2.2.2.1]; omega)
  obtain ⟨e1, e2, e3, e4, -, e6⟩ := hash_env hE hI htb h hn hO
  have hsub : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht ↦ List.mem_cons_of_mem _ ht
  have hz : zeroStateTable ∈ absorbTables := List.mem_cons_self
  have hlen : zeroStateTable.2.length = 200 := List.length_replicate
  have hzt := (e3 _ hz).2
  have hza := e4 _ hz
  rw [hlen] at hzt hza
  have hdiv : 32 * cnt / 32 = cnt := Nat.mul_div_cancel_left _ (by decide)
  refine spec_step hhm hpc ?_ hr fun st' hpc' hsp' ⟨hd, ⟨hso, hsv⟩, hdf⟩ hr' ↦ ?_
  · unfold HashManyPre
    simp only [hdi, hsi, hdx, hcx, hr8, hr9, hdiv]
    exact ⟨e2, e1, fun t ht ↦ e3 t (hsub t ht), by omega, by omega, by omega, hI'.buf H h hn, hzt, hO.buf H h hn, ha, hza, fun t ht ↦ e4 t (hsub t ht), e6⟩
  · have hzs : lanesOf (bytesOf st.data.dmem (Kraken.label! zeroStateTable.1).toBitVec 200) = Vector.replicate 25 0 := state_lanes (by
      rw [ProverAsm.Commit.X64.Merkle.lanesBytes_zero]
      exact (e3 _ hz).1.1)
    simp only [hdi, hsi, hdx, hcx, hr8, hr9, hdiv, hzs] at hd
    simp only [hr8, hr9] at hso
    obtain ⟨k1, k2, k3, k4⟩ := own_back hE hI htb h hn hb (o := o') (c := 32 * cnt) hc (by omega) hsp' hdf hso hsv
    exact cont st' hpc' k1 k2 k3 k4 hd hr'

end

end

#guard_axioms keccak_call
#guard_axioms leaf_call
#guard_axioms many_call

end ProverAsm.Whir.Rec.OpenFirst
