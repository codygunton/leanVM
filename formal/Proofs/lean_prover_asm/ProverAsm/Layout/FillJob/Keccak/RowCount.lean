module

public import ProverAsm.Layout.FillJob.Keccak.RowSeg

/-!
# `KECCAK`'s rows: the first count's lookup

After the windows the code copies the row's 30 counts to the frame, 16 bytes at a time (`cpOk`, `cp_leaf`), and looks
up the first, which it still holds in a register (`c2E`): `C2Chk`, `c2_step`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize)

@[expose] public section

/-- The first count as the code holds it. -/
def c2E : Sym := .un (.bytes 0 4) .W64 (.load 23 32 8)

/-- **A frame word is copied from the row's words**: `p`'s bytes are those of a word of `statL` the leaf stores. -/
def cpOk (S : SState) (p : Nat × Nat × Val) : Bool :=
  Nat.ble (p.1 + p.2.1) (frameSize + 8) && Nat.blt 0 p.2.1 && match firstOverlap 0 p.1 p.2.1 S.mem with
    | some w => Nat.ble w.off p.1 && Nat.ble (p.1 + p.2.1) (w.off + w.n) && Nat.ble w.n 8 && match w.v with
      | .load 23 o m => Nat.beq m w.n && statL.contains (23, o + (p.1 - w.off), p.2.1, p.2.2)
      | _ => false
    | none => false

/-- **The walk past the output words' copy** passes: to the first count's lookup, the counts copied. -/
def C2Chk : Prop :=
  ∃ lv, run code jt cuts rC2.i rC2.S = some lv ∧
    (lkChk rC2 (known runT ([(c2E, .ix 13)] ++ Ph.N.res (.gw 0))) c2E (.bin .shr .W32 c2E (.lit 16)) (.var 44) (qN 0) lv
    &&
      atNx (qN 0) (fun B S => svKeep (kσ rC2 B S) ioG && (qL' 0).all (cpOk S)) lv) = true

end

public section

theorem low32_ext {a b : BitVec 64} (h : ∀ t < 4, Sym.byteOf a t = Sym.byteOf b t) :
    a.toNat % 2 ^ 32 = b.toNat % 2 ^ 32 := by
  have e : ∀ t < 4, a.toNat / 2 ^ (8 * t) % 256 = b.toNat / 2 ^ (8 * t) % 256 := fun t ht => by
    have := congrArg UInt8.toNat (h t ht)
    simpa [Sym.byteOf] using this
  have h0 := e 0 (by decide)
  have h1 := e 1 (by decide)
  have h2 := e 2 (by decide)
  have h3 := e 3 (by decide)
  norm_num at h0 h1 h2 h3 ⊢
  omega

section
variable [Host] {k : Nat} {J : Job}

/-- A byte of a word the row's cuts know, in memory at the cut. -/
theorem stat_byte (hJ : Start J) {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat}
    (hR : RowIn J j g st.data) {p : Nat × Nat × Nat × Val} (hp : p ∈ statL) {u : Nat} (hu : u < p.2.2.1) :
    st.data.dmem.get? ((A.envAt k g st.data).base p.1 + BitVec.ofNat 64 (p.2.1 + u)) =
      some (Sym.byteOf (J.val j p.2.2.2) u) := by
  obtain ⟨hw, hrd⟩ := hR.stat p hp
  rw [base_row hcA (statL_base p hp).2.1, ← add_off, reads_same hJ.pre hJ.s8 hcA.k hA (hrd u hu),
    ProverAsm.Runtime.WordAt.byte hw hu]
  rw [show (256 : Nat) ^ u = 2 ^ (8 * u) by rw [Nat.pow_mul]]
  rfl

/-- **A copied frame word.** -/
theorem cp_leaf (hJ : Start J) {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat}
    (hR : RowIn J j g st.data) {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d)
    {L : List (Nat × Nat × Val)} (h : L.all (cpOk S) = true) : FrW J j L d := by
  intro p hp u hu
  have h := List.all_eq_true.mp h p hp
  simp only [cpOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨hle, -⟩, h⟩ := h
  have hr := frame_region hcA.k hA st.data
  have hsz : shape.fs = frameSize + 8 := rfl
  split at h
  · rename_i w hw
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h8⟩, h⟩ := h
    split at h
    · rename_i o m hv
      simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem] at h
      obtain ⟨rfl, hs⟩ := h
      rw [hm.mem 0 _ _ hr _ (by rw [hsz]; omega)]
      unfold memByte
      rw [findWrite_some hw (by omega) (by omega) (by omega), hv]
      show some (Sym.byteOf ((A.envAt k g st.data).load 23 o w.n) (p.1 + u - w.off)) = _
      rw [byteOf_load (by omega) h8, show o + (p.1 + u - w.off) = o + (p.1 - w.off) + u by omega]
      have := stat_byte hJ hcA hA hR hs hu
      exact congrArg (fun x => some (x.getD 0)) this
    · cases h
  · cases h

theorem c2E_eval (hJ : Start J) {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat}
    (hR : RowIn J j g st.data) : c2E.eval (A.envAt k g st.data) = J.val j (.ix 13) := by
  show bytesOf ((A.envAt k g st.data).load 23 32 8) 0 4 = BitVec.ofNat 64 (J.ix j 13)
  have hlt := hR.lt 13
  have h := low32_ext (a := (A.envAt k g st.data).load 23 32 8) (b := BitVec.ofNat 64 (J.ix j 13)) fun t ht => by
    rw [byteOf_load (by omega) (by decide)]
    have := stat_byte hJ hcA hA hR (p := (23, 32, 4, .ix 13)) (by decide) (u := t) ht
    exact congrArg (·.getD 0) this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := J.ix j 13) (by omega)] at h
  simp only [Sym.bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- **From the windows to the first count's lookup.** -/
theorem c2_step (hp : Placed code k) (hJ : Start J) (h : C2Chk) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 rC2 (LkAt J 0 (runT ++ ioT) noF .N) g st) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧ AtNx J k (qN 0) (QX J (qL' 0)) g' st') st := by
  obtain ⟨lv, hw, hchk⟩ := h
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hchk, hcp⟩ := hchk
  have hcA : RCut rC2 := by
    simp only [lkChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1.1.1.1.1.1.1
  have hA' : At2 k J.m0 8 J.Out H0 rC2 (LkAt J 0 runT (fun j g _ => Vals J j ioT g) .N) g st := by
    obtain ⟨j, hR, hT, -⟩ := hA.p
    exact { hA with p := ⟨j, hR, fun p hp => hT p (List.mem_append_left _ hp),
      fun p hp => hT p (List.mem_append_right _ hp), trivial⟩ }
  refine look_step hJ hA' (.inr (.inl rfl)) hchk (fun j hR _ p hp => ?_) (fun j hR _ hx _ l hl B hB hs d hm => ?_)
    fun hret _ cont => walkK hp hJ hcA.k hA hw hret cont
  · obtain rfl := List.mem_singleton.mp hp
    exact c2E_eval hJ hcA hA hR
  · have h := atNx_leaf hcp hl hB hs
    simp only [Bool.and_eq_true] at h
    exact ⟨cp_leaf hJ hcA hA hR hm h.2, fun p hp => (gOf_svKeep h.1 (List.mem_map_of_mem hp)).trans (hx p hp)⟩

end

end

end ProverAsm.Layout.FillJob.Keccak
