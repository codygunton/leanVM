module

public import ProverX64V3Clmul.Shim.StartK.HoleForms
public import ProverX64V3Clmul.Shim.StartK.FGHint
public import ProverX64V3Clmul.Shim.StartK.FGMove

/-!
# `start`'s phase F: the hint pushed (`dh` to `pushed`)

`decode_hint` succeeded: the leaf copies the hint's 40 bytes from `16(%rsp)` to `880(%rsp)` and
calls `push_mut::<isa::RHint>` on the list at `328(%rsp)`, which copies them to the buffer's slot
`len` (`PushMutSpecH`).
- `cut_byte`, `frame_field`, `fieldOf_frame`: a cut's frame word's bytes, its `fieldOf`;
- `SBase.perm`: `SBase` with the blocks in another order;
- `listBlocks_push`: a list's blocks with one hint more, the old ones' bytes kept;
- `slot_notin`: a buffer's byte off the slot `len`;
- `dh_pushed`: `push_mut`'s call, at `pushed`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (RHint Op)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Model.End.Repr (RHintAt VecBody elemAddr)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-! ## Blocks -/

/-- **`SBase` with the blocks in another order.** -/
theorem SBase.perm [Kraken.Labels] {c : SC} {todo todo' : List HeapBlock} {d : MachineData}
    (hp : todo.Perm todo') (h : SBase c todo d) : SBase c todo' d := by
  obtain ⟨hdf, ⟨σ, hn, ht, hlf⟩, hr, hk, hag⟩ := h
  exact ⟨hdf, ⟨σ, hn, ⟨hp.nodup_iff.mp ht.1, fun b hb ↦ ht.2 b (hp.mem_iff.mpr hb)⟩,
    ⟨hlf.1.1, fun b hb ↦ (hlf.1.2 b hb).imp_right (And.imp_right hp.mem_iff.mp)⟩, hlf.2⟩, hr, hk,
    hag⟩

/-- **A list's blocks with one hint more**: the first `len` hints' blocks as in `d` (their bytes
kept), the new hint's, the buffer. -/
theorem listBlocks_push {d d' : DataMem} {cap p len : Nat}
    (hel : ∀ j < len, AgreeAt d d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 40) :
    listBlocks d' cap p (len + 1) =
      ProverAsm.Model.End.arrayBlocks 40 p len (ProverAsm.Model.End.rhintBlocks d) ++
        (ProverAsm.Model.End.rhintBlocks d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * len)) ++
          vecBlock 40 cap p) := by
  unfold listBlocks ProverAsm.Model.End.arrayBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  congr 1
  refine List.flatMap_congr fun j hj ↦ ?_
  have he := hel j (List.mem_range.mp hj)
  rw [Drop.Hints.rhintBlocks_eq, Drop.Hints.rhintBlocks_eq]
  have e4 : ProverAsm.Runtime.wordOf d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 4 =
      ProverAsm.Runtime.wordOf d (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 4 := by
    have := he.wordOf (o := 0) (w := 4) (by decide)
    simpa using this
  have ef : ∀ k < 4, fieldOf d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) k =
      fieldOf d (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) k :=
    fun k hk ↦ he.field (by omega)
  rw [e4, ef 1 (by decide), ef 2 (by decide), ef 3 (by decide)]

/-- **A buffer's byte off the slot `len`**: not one of the slot's 40 bytes. -/
theorem slot_notin {p cap len t : Nat} (hnw : p + 40 * cap < 2 ^ 64) (hlen : len < cap)
    (ht : t < 40 * cap) (hout : t < 40 * len ∨ 40 * len + 40 ≤ t) :
    ¬ InRange (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * len)) 40
      (BitVec.ofNat 64 p + BitVec.ofNat 64 t) := by
  have hp : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), hp]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hp]
  omega

section
variable [Host] {c : SC}

/-! ## Frame words -/

/-- **A cut's frame word's bytes**: the word `slotW X (.var j)` holds ghost `j`'s bytes. -/
theorem cut_byte {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own)) {X j : Nat}
    (hw : slotW X (.var j) ∈ A.words) {i : Nat} (hi : i < 8) :
    s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot X + i)) = some (byteOf (g j) i) := by
  have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  have := hA.m.known _ hw i hi
  simp only [slotW] at this
  rw [hb] at this
  exact this

/-- `fieldOf` of a frame object's word `k`, as the frame's word at `o + 8 k`. -/
theorem fieldOf_frame (d : DataMem) (o k : Nat) :
    fieldOf d (c.base + BitVec.ofNat 64 o) k = fieldOf d (c.base + BitVec.ofNat 64 (o + 8 * k)) 0 := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    ProverAsm.Model.End.Repr.addr_add]

/-- **A cut's frame word**, read in memory that agrees with the cut's on its 8 bytes. -/
theorem frame_field {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own)) {X j : Nat}
    (hw : slotW X (.var j) ∈ A.words) {d : DataMem}
    (hag : ∀ i < 8, d.get? (c.base + BitVec.ofNat 64 (slot X + i)) =
      s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot X + i))) :
    fieldOf d (c.base + BitVec.ofNat 64 (slot X)) 0 = (g j).toNat := by
  have e : ProverAsm.Runtime.wordOf d (c.base + BitVec.ofNat 64 (slot X)) 8 =
      ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 (slot X)) 8 :=
    ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
      rw [ProverAsm.Model.End.Repr.addr_add]; exact hag i hi
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, e]
  exact frame_word hA0 hA hw

/-! ## `push_mut`'s call -/

/-- `push_mut`'s results' words: the list's header at `328(%rsp)` (ghosts `74` to `76`). -/
def pushM : List (Nat × Nat × Nat) := [(0, 336, 74), (0, 344, 75), (0, 352, 76)]

/-- The leaf's writes: the return slot, the hint's copy at `880(%rsp)`. -/
def dhLim : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 888, 896), (0, 920, 928), (0, 912, 920), (0, 904, 912), (0, 896, 904)]

theorem dhLim_out {o : Nat} (h8 : 8 ≤ o) (ho : o < 888) : ∀ q ∈ dhLim, o < q.2.1 ∨ q.2.2 ≤ o := by
  intro q hq
  simp only [dhLim, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The hint's 40 bytes, as ghosts `78` to `82` hold them. -/
def hintBytes (g : Nat → BitVec 64) : List UInt8 :=
  (List.range 40).map fun t ↦ byteOf (g (78 + t / 8)) (t % 8)

theorem hintBytes_get (g : Nat → BitVec 64) {t : Nat} (ht : t < (hintBytes g).length) :
    (hintBytes g)[t] = byteOf (g (78 + t / 8)) (t % 8) := by
  simp [hintBytes]

theorem hintBytes_length (g : Nat → BitVec 64) : (hintBytes g).length = 40 := by
  simp [hintBytes]

/-- `dh`'s words holding the hint. -/
theorem dh_hintWords : ∀ k < 5, slotW (16 + 8 * k) (.var (78 + k)) ∈ dh.words := by decide

/-- **`push_mut`** of the hint `decode_hint` gave, on the list: the list one longer, at `pushed`. -/
theorem dh_pushed (h : SHyp c)
    (hpush : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c dh (PDh c) g s) {s1 : MachineState}
    (hm : Match (dh.envAt c.k g s.data) wDh.S1 s1.data)
    (hc : (SBool.cmp .eq .W32 (.var 78) (.lit 18446744073709551615)).eval
      (dh.envAt c.k g s.data) = false)
    (hpc : Stop.Ok (dh.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 403)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c pushed (PPushed c) (gC σDh1_pushed [] pushM (dh.envAt c.k g s.data) s2.data)
        s2) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, acc, orc, r, hR, hne, h60, h62, h77, hlt, h72, h73,
    hlead, hcons, h74, h76, h75, h75a, hcap, hbody, hres⟩ := hA.p
  have henv : (dh.envAt c.k g s.data).vars = g := rfl
  have h78 : ¬ (g 78).toNat % 2 ^ 32 = 2 ^ 32 - 1 := fun he ↦ by
    have := (w32_ones hc).mp he
    cases this
  obtain ⟨hh, arms', rfl, -, hRH, hF⟩ : ∃ hh arms', r = .ok (hh, arms') ∧
      (g 78).toNat % 2 ^ 32 < 16 ∧ RHintAt s.data.dmem (c.base + BitVec.ofNat 64 24) hh ∧
      FCore c (lo g) s.data names prog m lists arms'
        (listBlocks s.data.dmem (g 74).toNat (g 75).toNat acc.length ++
          ProverAsm.Model.End.rhintBlocks s.data.dmem (c.base + BitVec.ofNat 64 24)) := by
    rcases hres with ⟨-, -, h1, -⟩ | hr
    · exact absurd h1 h78
    · exact hr
  have hrs : dh.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0⟩ := ckDh1_pushed
  have hw := callOk2_ww hok
  have hclim : limOk dh [(0, 336, 360)] = true := by decide +kernel
  have hfr0 : (dh.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 rfl hA.fixed s.data _
  have hb0 : (dh.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 336 := leaf_ptr0 rfl hA.fixed hm hrdi0
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 888 := leaf_ptr0 rfl hA.fixed hm hrsi0
  -- The run's next record, the one `decode_hint` decoded.
  have hrl := runLen_le rest
  obtain ⟨rec, these, hL⟩ : ∃ rec these,
      (rest.take (runLen rest)).drop acc.length = rec :: these :=
    List.exists_cons_of_ne_nil fun he ↦ by
      have := congrArg List.length he
      simp only [List.length_drop, List.length_take, List.length_nil] at this
      omega
  rw [hL] at hlead hcons
  have hlead' : Leads (start c.hd c.ct) (o ++ orc)
      (listAt names m (pcOf (rest.getD 0 [])) (acc ++ [hh]) these (rest.drop (runLen rest)) arms' >>=
        restF c.hd c.ct names prog) :=
    hlead.trans (Leads.bind_left (listAt_hint hcons))
  have hthese : (rest.take (runLen rest)).drop (acc ++ [hh]).length = these := by
    rw [List.length_append, List.length_singleton, ← List.tail_drop, hL, List.tail_cons]
  -- The list's buffer, its slot `len`.
  set cap := (g 74).toNat with hcapd
  set p := (g 75).toNat with hpd
  set len := acc.length with hlend
  have hcap0 : cap ≠ 0 := by omega
  set Bf : HeapBlock := (BitVec.ofNat 64 p, 40 * cap) with hBfd
  set slotA : BitVec 64 := BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * len) with hslotd
  set H := ProverAsm.Model.End.rhintBlocks s.data.dmem (c.base + BitVec.ofNat 64 24) with hHd
  set AB := ProverAsm.Model.End.arrayBlocks 40 p len (ProverAsm.Model.End.rhintBlocks s.data.dmem)
    with hABd
  set X := nameOpBlocks (lo g) ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA with hXd
  have hLs : listBlocks s.data.dmem cap p len = AB ++ [Bf] := by
    show AB ++ vecBlock 40 cap p = AB ++ [Bf]
    unfold vecBlock
    simp only [hcap0, ↓reduceIte]
    rfl
  obtain ⟨-, ⟨σ0, hn0, ht0, -⟩, -, -, -⟩ := hF.base
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hmemT : ∀ b, b ∈ X ++ (AB ++ [Bf] ++ H) → b ∈ X ++ (listBlocks s.data.dmem cap p len ++ H) :=
    fun b hb ↦ by rw [hLs]; exact hb
  have hnd : (X ++ (AB ++ [Bf] ++ H)).Nodup := by rw [← hLs]; exact ht0.1
  have hBf : Bf ∈ X ++ (listBlocks s.data.dmem cap p len ++ H) :=
    hmemT _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))))
  have hBfl := (ht0.2 Bf hBf).1
  have hBfm := hn0.2.1.2.2 Bf hBfl
  have hpt : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := (g 75).isLt; omega)
  have hpnw : p + 40 * cap < 2 ^ 64 := by
    have h' : (BitVec.ofNat 64 p).toNat + 40 * cap < 2 ^ 64 := hBfm.2.2.2.2.2
    rwa [hpt] at h'
  have hslotnw : NoWrap slotA 40 := by
    unfold NoWrap
    rw [hslotd, toNat_add_ofNat _ _ (by omega), hpt]
    omega
  -- Bytes of the slot: in the buffer, fresh.
  have hslot_eq : ∀ t, slotA + BitVec.ofNat 64 t = Bf.1 + BitVec.ofNat 64 (40 * len + t) := fun t ↦
    ProverAsm.Model.End.Repr.addr_add _ _ _
  let T : BitVec 64 → Prop := fun a ↦ InRange slotA 40 a
  have hT : ∀ a, T a → c.rc.Fresh a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := inRange_exists hslotnw ha
    rw [hslot_eq]
    exact (ht0.2 Bf hBf).2.1 _ (by show 40 * len + t < 40 * cap; omega)
  -- Every other block's byte is off the slot.
  have hnotT : ∀ b ∈ X ++ (listBlocks s.data.dmem cap p len ++ H), b ≠ Bf → ∀ i < b.2,
      ¬ T (b.1 + BitVec.ofNat 64 i) := fun b hb hne i hi hT' ↦ by
    obtain ⟨t, ht, he⟩ := inRange_exists hslotnw hT'
    rw [hslot_eq] at he
    exact live_apart hn0.2.1 (ht0.2 b hb).1 hBfl hne hi (show 40 * len + t < 40 * cap by omega) he
  have hne_X : ∀ b ∈ X, b ≠ Bf := fun b hb he ↦
    List.disjoint_of_nodup_append hnd hb (he ▸ List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  have hne_H : ∀ b ∈ H, b ≠ Bf := fun b hb he ↦ by
    have hnd2 := (List.nodup_append.mp hnd).2.1
    exact List.disjoint_of_nodup_append hnd2 (List.mem_append_right _ (List.mem_singleton_self _))
      (he ▸ hb)
  have hne_A : ∀ b ∈ AB, b ≠ Bf := fun b hb he ↦ by
    have hnd3 := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
    exact List.disjoint_of_nodup_append hnd3 hb (he ▸ List.mem_singleton_self _)
  -- The leaf keeps the list's header.
  have hdirty : ∀ i, 336 ≤ i → i < 360 →
      ¬ InLim (dh.envAt c.k g s.data) dhLim (c.base + BitVec.ofNat 64 i) := fun i h1 h2 ↦
    frame_not_lim h hrs hA.fixed (by decide) (by omega) (dhLim_out (by omega) (by omega))
  have hfsel : ∀ (d : DataMem), (∀ i, 336 ≤ i → i < 360 →
      d.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i)) →
      fieldOf d (c.base + BitVec.ofNat 64 336) 0 = cap ∧
        fieldOf d (c.base + BitVec.ofNat 64 336) 1 = p ∧
        fieldOf d (c.base + BitVec.ofNat 64 336) 2 = (g 76).toNat := fun d hd ↦ by
    rw [fieldOf_frame d 336 1, fieldOf_frame d 336 2]
    refine ⟨frame_field (A := dh) (X := 328) rfl hA (by decide) fun i hi ↦ hd _ (by simp only [slot]; omega)
        (by simp only [slot]; omega),
      frame_field (A := dh) (X := 336) rfl hA (by decide) fun i hi ↦ hd _ (by simp only [slot]; omega)
        (by simp only [slot]; omega),
      frame_field (A := dh) (X := 344) rfl hA (by decide) fun i hi ↦ hd _ (by simp only [slot]; omega)
        (by simp only [slot]; omega)⟩
  -- The hint's bytes at `16(%rsp)` and their copy at `880(%rsp)`.
  have hsrc : ∀ t < 40, s.data.dmem.get? (c.base + BitVec.ofNat 64 24 + BitVec.ofNat 64 t) =
      some (byteOf (g (78 + t / 8)) (t % 8)) := fun t ht ↦ by
    rw [ProverAsm.Model.End.Repr.addr_add,
      show 24 + t = slot (16 + 8 * (t / 8)) + t % 8 by simp only [slot]; omega]
    exact cut_byte rfl hA (dh_hintWords (t / 8) (by omega)) (Nat.mod_lt _ (by decide))
  have hcopy : BytesAt s1.data.dmem (c.base + BitVec.ofNat 64 888) (hintBytes g) := fun t ht ↦ by
    have ht' : t < 40 := hintBytes_length g ▸ ht
    rw [ProverAsm.Model.End.Repr.addr_add, hm.mem 0 c.base (fsz + 8) hfr0 (888 + t) (by omega),
      hintBytes_get g ht]
    unfold memByte
    rw [show 888 + t = 888 + 8 * (t / 8) + t % 8 by omega,
      cpDh1 (t / 8) (by omega) (t % 8) (Nat.mod_lt _ (by decide))]
    rfl
  refine plain_call h hrs rfl hA hF.base (fun r _ _ h6 hr ↦ absurd (regions_lt hr)
      (by show ¬ r < 6; omega)) hm hpc hw hlim hrsp0
    (Pc := fun σ m ↦ let v := reg m .rdi; let cap := fieldOf m.dmem v 0
        let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
      Callees.FPre c.rt c.S σ [(.rdi, 24)] m ∧ (hintBytes g).length = 40 ∧
        BytesAt m.dmem (reg m .rsi) (hintBytes g) ∧
        len < cap ∧ 40 * cap < 2 ^ 63 ∧ (ptr, 40 * cap) ∈ σ.live ∧
        Disjoint [(reg m .rsi, 40), (ptr, 40 * cap), (v, 24), stackRegion m c.S] ∧
        NotOwned σ [(reg m .rsi, 40)] ∧ GotApart (reg m .rsi) 40)
    (Qc := fun σ m m' ↦ let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
        let len := fieldOf m.dmem v 2
      m'.df = false ∧ ∃ σ', RtPost c.rt c.S σ σ' (fun p ↦ InRange v 24 p ∨
          InRange (ptr + BitVec.ofNat 64 (40 * len)) 40 p) m m' ∧ NoGift σ σ' m ∧
        σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
        fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + 1 ∧
        BytesAt m'.dmem (ptr + BitVec.ofNat 64 (40 * len)) (hintBytes g) ∧ HoleKept m m')
    (fun σ ↦ hpush σ (hintBytes g)) rfl (res := []) (resM := pushM) hok (by decide) rfl rfl hcv
    hclim (by decide) (T := T) hT (fun _ ↦ []) (fun σ hn ht hpre hdf hkp hrsp hsame hag ↦ ?_)
    fun σ d2 hb1 hn1 hsame hb2 hfr hblk _ hq ↦ ?_
  · ------------------------------------------------------------------ the precondition, the post
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hsame _ (hdirty i h1 h2)
    dsimp only
    rw [hrdi, hrsi]
    have hBfl1 : Bf ∈ σ.live := (ht.2 Bf hBf).1
    have hBfm1 := hn.2.1.2.2 Bf hBfl1
    have hfresh : ∀ i < 40 * cap, c.rc.Fresh (Bf.1 + BitVec.ofNat 64 i) := (ht.2 Bf hBf).2.1
    obtain ⟨hmV, hnwV, hapV, hnoV, hgV⟩ :=
      obj_frame h hn hkp hrsp (o := 336) (n := 24) (by decide) (by decide) (by decide)
    obtain ⟨-, hnwR, hapR, hnoR, hgR⟩ :=
      obj_frame h hn hkp hrsp (o := 888) (n := 40) (by decide) (by decide) (by decide)
    have hnwB : NoWrap Bf.1 Bf.2 := hBfm1.2.1
    have hnwS : NoWrap (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap
      rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    -- The frame's bytes are not fresh: apart from the buffer.
    have hfrB : ∀ {o n : Nat}, 0 < n → o + n ≤ fsz + 8 → Apart (c.base + BitVec.ofNat 64 o) n Bf.1 Bf.2 :=
      fun hn0' hon ↦ apart_of_bytes (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        hnwB hn0' (by show 0 < 40 * cap; omega) fun i hi hin ↦
          (held_inFrame h (inFrame_of h hn0' hon hin)).not_fresh (hfresh i hi)
    have hBS : Apart Bf.1 Bf.2 (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) :=
      apart_symm (apart_of_bytes hnwS hnwB (by omega) (by show 0 < 40 * cap; omega)
        fun i hi hin ↦ scratchRet_not_fresh h hrsp hin (hfresh i hi))
    refine ⟨⟨⟨hdf, hpre, fun q hq ↦ ?_, ?_⟩, hintBytes_length g, hcopy, ?_, ?_, ?_, ?_, ?_,
      hgR⟩, ?_⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      subst hq
      rw [hrdi]
      exact ⟨hmV, hnwV, hapV, hnoV, hgV⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil]
      exact List.pairwise_singleton _ _
    · rw [f0, f2, h76]; omega
    · rw [f0, h74]; omega
    · rw [f0, f1]; exact hBfl1
    · -- The four regions apart.
      rw [f0, f1]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
        ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [hnwR, hnwB, hnwV, hnwS]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hfrB (o := 888) (n := 40) (by decide) (by decide)
        · dsimp only
          unfold Apart
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
          omega
        · exact hapR
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        · exact apart_symm (hfrB (o := 336) (n := 24) (by decide) (by decide))
        · exact hBS
      · simp only [List.mem_singleton] at hr
        subst hr
        exact hapV
    · rintro q ⟨r, hr, hq⟩
      simp only [List.mem_singleton] at hr
      subst hr
      obtain ⟨t, ht, rfl⟩ := inRange_exists hnwR hq
      exact hnoR t ht
    · -- The post: `push_mut` writes the header and the slot, allocates nothing.
      rintro m' ⟨hdf', σ', hrp, hng, hlive, -, -, -, -, hH⟩
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ ?_, hng, by rw [hlive]; rfl, List.nodup_nil,
        fun _ hb ↦ (List.not_mem_nil hb).elim⟩
      rcases ha with ha | ha
      · refine .inl ⟨(0, 336, 360), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 336).toNat = c.base.toNat + 336 :=
          toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · refine .inr ?_
        rw [f1, f2, h76] at ha
        exact ha
  · ------------------------------------------------------------------ `pushed`'s facts
    obtain ⟨hdf', σ', hrp, hng, hlive, hf0, hf1, hf2, hby, hH⟩ := hq
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hsame _ (hdirty i h1 h2)
    rw [hrdi] at hf0 hf1 hf2 hby
    rw [f1, f2, h76] at hby
    rw [f2, h76] at hf2
    rw [f0] at hf0
    rw [f1] at hf1
    -- The frame from `24` to `64`, and the map's header, kept.
    have hfrK : ∀ o, 8 ≤ o → o < 888 → (o < 336 ∨ 360 ≤ o) →
        d2.dmem.get? (c.base + BitVec.ofNat 64 o) = s.data.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun o h8 ho h1 ↦ hfr _
        (inFrame_of h (o := o) (n := 1) (by decide) (by omega) (by
          show (c.base + BitVec.ofNat 64 o - (c.base + BitVec.ofNat 64 o)).toNat < 1
          simp))
        (frame_not_lim h hrs hA.fixed (by decide) (by omega) (by
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq; simp only; omega))
        (frame_not_lim h hrs hA.fixed (by decide) (by omega) (dhLim_out h8 ho))
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
      show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact hfrK _ (by simp only [slot]; omega) (by simp only [slot]; omega)
        (by simp only [slot]; omega)
    -- The blocks off the slot kept.
    have hkeep : ∀ b ∈ X ++ (listBlocks s.data.dmem cap p len ++ H), b ≠ Bf →
        AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb hne i hi ↦
      hblk b hb i hi (hnotT b hb hne i hi)
    have hel : ∀ j < len, AgreeAt s.data.dmem d2.dmem
        (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 40 := fun j hj i hi ↦ by
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact hblk Bf hBf (40 * j + i) (by show 40 * j + i < 40 * cap; omega)
        (slot_notin hpnw (by omega) (by omega) (by omega))
    have hmv : Moved s.data.dmem d2.dmem (c.base + BitVec.ofNat 64 24)
        (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * len)) 40 := fun t ht ↦ by
      have hb' := hby t (by rw [hintBytes_length]; exact ht)
      rw [hb', hintBytes_get g (by rw [hintBytes_length]; exact ht), hsrc t ht]
    have hHag : ∀ b ∈ H, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_right _ (List.mem_append_right _ hb)) (hne_H b hb)
    have hL2 : listBlocks d2.dmem cap p (len + 1) = AB ++ (H ++ [Bf]) := by
      rw [listBlocks_push hel, rhintBlocks_move hmv]
      show AB ++ (H ++ vecBlock 40 cap p) = AB ++ (H ++ [Bf])
      unfold vecBlock
      simp only [hcap0, ↓reduceIte]
      rfl
    simp only [List.append_nil] at hb2
    have hb2' : SBase c (X ++ listBlocks d2.dmem cap p (len + 1)) d2 := by
      refine SBase.perm ?_ hb2
      rw [hL2, hLs]
      refine List.Perm.append_left X ?_
      rw [List.append_assoc]
      exact List.Perm.append_left AB List.perm_append_comm
    have h1 : 1 ≤ lists := hR.lists_pos hne
    obtain ⟨hF2, -⟩ := FCore.frame hF h1
      (fun b hb ↦ hkeep b (List.mem_append_left _ hb) (hne_X b hb)) hhdr hb2'
    -- The ghosts after the call.
    have henv' : ∀ j, j ≠ 74 → j ≠ 75 → j ≠ 76 →
        gC σDh1_pushed [] pushM (dh.envAt c.k g s.data) d2 j = g j := fun j a1 a2 a3 ↦ by
      rw [gC_sv rfl (by simp [pushM, a1.symm, a2.symm, a3.symm])]
      unfold sv σDh1_pushed
      by_cases e60 : j = 60
      · subst e60; rfl
      by_cases e61 : j = 61
      · subst e61; rfl
      by_cases e31 : j = 31
      · subst e31; rfl
      by_cases e62 : j = 62
      · subst e62; rfl
      by_cases e72 : j = 72
      · subst e72; rfl
      by_cases e73 : j = 73
      · subst e73; rfl
      rw [lookup_none (by simp; omega)]
      rfl
    have hwd : ∀ o, 8 ≤ o → o + 8 ≤ fsz + 8 →
        (word d2.dmem (c.base + BitVec.ofNat 64 o)).toNat =
          fieldOf d2.dmem (c.base + BitVec.ofNat 64 o) 0 := fun o h8 ho ↦ by
      have hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
      unfold fieldOf
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact word_toNat' fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))
    have g74 : gC σDh1_pushed [] pushM (dh.envAt c.k g s.data) d2 74 = g 74 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 336, 74)) rfl rfl, hb0, hwd 336 (by omega) (by omega), hf0]
    have g75 : gC σDh1_pushed [] pushM (dh.envAt c.k g s.data) d2 75 = g 75 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 344, 75)) rfl rfl, hb0, hwd 344 (by omega) (by omega),
        ← fieldOf_frame d2.dmem 336 1, hf1]
    have g76 : (gC σDh1_pushed [] pushM (dh.envAt c.k g s.data) d2 76).toNat = len + 1 := by
      rw [gC_mem (q := (0, 352, 76)) rfl rfl, hb0, hwd 352 (by omega) (by omega),
        ← fieldOf_frame d2.dmem 336 2, hf2]
    have hlo : lo (gC σDh1_pushed [] pushM (dh.envAt c.k g s.data) d2) = lo g :=
      lo_congr fun j hj ↦ henv' j (by omega) (by omega) (by omega)
    -- The list's hints, the new one last.
    have hbody2 : VecBody d2.dmem 40 8 (RHintAt d2.dmem) cap p (acc ++ [hh]) := by
      obtain ⟨hl, hc63, hp0, hpal, hel'⟩ := hbody
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, hc63, hp0, hpal,
        fun j hj ↦ ?_⟩
      rw [List.length_append, List.length_singleton] at hj
      by_cases hjl : j < len
      · rw [List.getElem_append_left hjl]
        obtain ⟨hmp, hel1⟩ := hel' j hjl
        have hag := hel j hjl
        refine ⟨hag.mapped hmp, RHintAt.frame hag (fun b hb ↦ hkeep b ?_ ?_) hel1⟩
        · refine List.mem_append_right _ (List.mem_append_left _ ?_)
          rw [hLs]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hjl, hb⟩)
        · exact hne_A b (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hjl, hb⟩)
      · have hj' : j = len := by omega
        subst hj'
        have hlast : (acc ++ [hh])[len]'(by rw [List.length_append, List.length_singleton]; omega) =
            hh := by simp [hlend]
        rw [hlast]
        refine ⟨fun i hi ↦ ?_, RHintAt.move hmv hHag hRH⟩
        have hb' := hby i (by rw [hintBytes_length]; exact hi)
        show (d2.dmem.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * len) +
          BitVec.ofNat 64 i)).isSome
        rw [hb']
        rfl
    refine ⟨o ++ orc, names, prog, m, lists, arms', rest, acc ++ [hh], ?_, hne, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
    · rw [henv' 61 (by decide) (by decide) (by decide)]; exact hR
    · rw [henv' 60 (by decide) (by decide) (by decide)]; exact h60
    · rw [henv' 62 (by decide) (by decide) (by decide)]; exact h62
    · rw [henv' 77 (by decide) (by decide) (by decide)]; exact h77
    · simp
    · rw [List.length_append, List.length_singleton]; omega
    · rw [henv' 72 (by decide) (by decide) (by decide), henv' 61 (by decide) (by decide) (by decide),
        List.length_append, List.length_singleton, Nat.add_sub_cancel]
      exact h72
    · rw [henv' 73 (by decide) (by decide) (by decide), List.length_append, List.length_singleton,
        Nat.add_sub_cancel]
      exact h73
    · rw [hthese]; exact hlead'
    · rw [g74]; exact h74
    · rw [g76, List.length_append, List.length_singleton]
    · rw [g75]; exact h75
    · rw [g75]; exact h75a
    · rw [g74, g75]; exact hbody2
    · rw [hlo, g74, g75, List.length_append, List.length_singleton]
      exact hF2

/-- **After `decode_hint`**: its failure at `dhErr`, or the hint pushed at `pushed`. -/
theorem dh_step (h : SHyp c) (hp : Placed code c.k)
    (hpush : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 c.rt c.S)
    {Q : MachineState → Prop}
    (kErr : ∀ g s, AtS c dhErr (PDhErr c) g s → Eventually (step1 Host.exe) Q s)
    (kPushed : ∀ g s, AtS c pushed (PPushed c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c dh (PDh c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  refine At2.walk hp hA wDh ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kErr _ s1 (dh_dhErr h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ (dh_pushed h hpush hA hm hc.1 hpc).bind fun s2 h2 ↦ kPushed _ s2 h2,
      trivial⟩

end

end

end ProverX64V3Clmul.Shim.StartK
