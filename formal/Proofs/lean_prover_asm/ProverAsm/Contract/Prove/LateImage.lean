module

public import ProverAsm.Commit.X64.Ood.Entry.TraceOff
public import ProverAsm.Contract.Prove.ImageStages
public import ProverAsm.Contract.Prove.ImageTables
public import ProverAsm.Contract.Prove.HoldCommit
public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Model.End.Repr
import ProverAsm.Heavy

/-!
# What the code from 2656 to the commitment reads, from the image and from `prove_execution`'s arguments

`drop_commit` has two premises on memory that the code before 2656 does not write: `LendOff` (`TraceOff.lean`) and
`LateIn`.

- `lateStat_fixed`: each byte of the static data is one of Prove's image, or of a writable static or a thread-local.
- `stat_of_new`: so a heap block whose bytes were the runtime's or unmapped at the entry has none of them. This is the
  premise `hstat` of `lendOff_build`.
- `lateIn_of_run`: `LateIn` at 2656. The constants come from the image (`HeldTo`), and the IV and the public input from
  `ProveExecutionPre`, along a `RunSeg` to 2656. One premise is on the layout: `PlacementsAt`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics)
open ProverAsm.Contract.Transcript
open ProverAsm.Layout.X64.Committed (sizeConsts SizePre)
open ProverAsm.Statement.Transcript (digestSize)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open LeanVM LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

set_option Elab.async false

@[expose] public section

theorem at_add (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The lists -/

theorem commitTables_mem {t : Label × List UInt8} (ht : t ∈ commitTables) : t ∈ proveImage.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnly.tables
  unfold proveOnly
  simp only [List.mem_append]
  rcases List.mem_append.mp ht with h | h <;> simp only [h, true_or, or_true]

theorem oodTables_mem {t : Label × List UInt8} (ht : t ∈ oodTables) : t ∈ proveImage.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnly.tables
  unfold proveOnly
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

theorem vtable_mem {v : Label × Nat} (hv : v ∈ commitVtableReads) : v ∈ proveImage.reads :=
  List.mem_append_right _ hv

theorem rc_mem : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImage.tables :=
  keccakFTables_sub List.mem_cons_self

theorem sizeConsts_mem : ∀ t ∈ sizeConsts, t ∈ proveImage.tables := by decide +kernel

theorem sizeConsts_pos : ∀ t ∈ sizeConsts, 0 < t.2.length := by decide

theorem sizeConst_align : (".LCPI325_2", 16) ∈ proveImage.aligns := by decide +kernel

theorem threadSyms_mem : ∀ l ∈ threadSyms, l ∈ proveImage.got := by decide +kernel

theorem threadIndex_mem : ∀ l ∈ threadTlsIndexes, l ∈ proveImage.tls := by decide +kernel

theorem threadVtables_mem : (startVtableLabel, 32) ∈ proveImage.reads ∧ (handleVtableLabel, 40) ∈ proveImage.reads := by
  decide +kernel

theorem oodIndex_mem : inTaskTlsIndexLabel ∈ proveImage.tls ∧ workerIdTlsIndexLabel ∈ proveImage.tls := by
  decide +kernel

section
variable [Kraken.Labels] {σ σ' : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64}
  {cap : Nat} {m m' : MachineData} {sc : Scratches} {bs : List (BitVec 64 × Nat)} {Z : BitVec 64 → Prop} {S : Nat}

/-- A read-only object whose bytes no contract asks is one of the read-only bytes. -/
theorem read_fixed {I : Image} {l : Label × Nat} (hl : l ∈ I.reads) : (addrOf l.1, l.2) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))

/-- The vtables' regions are among the read-only bytes. -/
theorem vtables_fixed {vs : List (Label × Label)} (hv : ∀ v ∈ vs, (v.1, vtableCall + 8) ∈ commitVtableReads)
    {r : BitVec 64 × Nat} (hr : r ∈ ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables vs)) :
    r ∈ proveImage.fixed := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hw
  exact read_fixed (l := (v.1, vtableCall + 8)) (vtable_mem (hv v hv'))

omit [Kraken.Labels] in
theorem commitVtables_sub : ∀ v ∈ commitVtables ++ transformVtables, (v.1, vtableCall + 8) ∈ commitVtableReads := by
  intro v hv
  exact List.mem_map.mpr ⟨v, List.mem_append_left _ (List.mem_append_left _ hv), rfl⟩

omit [Kraken.Labels] in
theorem oodVtables_sub : ∀ v ∈ mleEvalVtables ++ fillEqVtables, (v.1, vtableCall + 8) ∈ commitVtableReads := by
  intro v hv
  refine List.mem_map.mpr ⟨v, ?_, rfl⟩
  rcases List.mem_append.mp hv with hv | hv
  · exact List.mem_append_left _ (List.mem_append_right _ hv)
  · exact List.mem_append_right _ hv

/-- **The constants of the commitment and what `ood_sample` reads are among the read-only bytes.** -/
theorem lateRo_fixed {r : BitVec 64 × Nat} (hr : r ∈ commitConsts ++ oodRo) : r ∈ proveImage.fixed := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact table_fixed (commitTables_mem ht)
    · exact vtables_fixed commitVtables_sub hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
          exact table_fixed (oodTables_mem ht)
        · exact vtables_fixed oodVtables_sub hr
      · obtain rfl := List.mem_singleton.mp hr
        have h := table_fixed rc_mem
        rwa [ProverAsm.Commit.X64.Keep.rcBytes_length] at h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact tls_fixed oodIndex_mem.1
      · exact tls_fixed oodIndex_mem.2

/-- **The static data is the image's**: each byte is in a read-only object, a writable static or a thread-local. -/
theorem lateStat_image (ht : sc.tbs 0 = tb) {q : BitVec 64} (hq : InRegions (lateStat sc) q ∨ ThreadRo q) :
    InRegions ((proveImage.fixed ++ proveImage.writable) ++ proveImage.cells tb) q := by
  have hfix : ∀ {r : BitVec 64 × Nat}, r ∈ proveImage.fixed → InRange r.1 r.2 q →
      InRegions ((proveImage.fixed ++ proveImage.writable) ++ proveImage.cells tb) q := fun hr hx =>
    ⟨_, List.mem_append_left _ (List.mem_append_left _ hr), hx⟩
  rcases hq with ⟨r, hr, hx⟩ | (⟨l, hl, hx⟩ | hx | hx) | ⟨l, hl, hx⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · have hc : (inTaskDtpoffLabel, 1) ∈ proveImage.locals := by decide +kernel
      refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, hc, rfl⟩), ?_⟩
      rw [← ht]
      exact hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hfix (slot_fixed claim_mem) hx
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨w, hw, h1, h2⟩ := statics_in hr
          refine ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), ?_⟩
          rw [h1]
          exact Nat.lt_of_lt_of_le hx h2
        · exact hfix (lateRo_fixed hr) hx
  · exact hfix (got_fixed (threadSyms_mem l hl)) hx
  · exact hfix (read_fixed threadVtables_mem.1) hx
  · exact hfix (read_fixed threadVtables_mem.2) hx
  · exact hfix (tls_fixed (threadIndex_mem l hl)) hx

/-- **Heap blocks that are new since the entry hold no byte of the static data.** The premise `hnew` says that each byte
of the blocks was the runtime's or unmapped at the entry. -/
theorem stat_of_new (h : CallImage proveImage σ tb off n unit R buf cap m) (ht : sc.tbs 0 = tb)
    (hnew : ∀ q, InRegions bs q → σ.own q ∨ (m.dmem.get? q).isNone) :
    ∀ q, InRegions bs q → ¬ InRegions (lateStat sc) q ∧ ¬ ThreadRo q := by
  have key : ∀ q, InRegions bs q → ¬ (InRegions (lateStat sc) q ∨ ThreadRo q) := fun q hq hx => by
    obtain ⟨r, hr, hin⟩ := lateStat_image ht hx
    have hh : Mapped m.dmem r.1 r.2 ∧ ¬ σ.own q := by
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨(h.held.held r hr).1, ((h.held.held r hr).2 q hin).1⟩
      · exact ⟨(h.held.cells r hr).1, ((h.held.cells r hr).2 q hin).1⟩
    rcases hnew q hq with ho | ho
    · exact hh.2 ho
    · have hm := BarFix.mapped hh.1 hin
      rw [Option.isNone_iff_eq_none.mp ho] at hm
      cases hm
  exact fun q hq => ⟨fun hx => key q hq (.inl hx), fun hx => key q hq (.inr hx)⟩

/-! ## A region that a piece of the run leaves alone -/

omit [Kraken.Labels] in
/-- The calls' stack and the frame, as one region. -/
theorem stack_frame {S : Nat} {m : MachineData} (h0 : S ≤ (rspOf m).toNat) (h1 : NoWrap (rspOf m) 2888) :
    NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 2888) ∧
      ∀ q, scratchRet m S q → InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) q := by
  have hsub := Fragment.sub_toNat h0
  have hn : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 2888) := by
    unfold NoWrap
    rw [hsub, ← Nat.add_assoc, Nat.sub_add_cancel h0]
    exact h1
  exact ⟨hn, fun q hq => Nat.lt_of_lt_of_le (m := S + 8) hq (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) S)⟩

omit [Kraken.Labels] in
/-- **A byte that is none of the start's `HeapByte`s** keeps its value, and at the end it is none of the runtime's and
in no live block. -/
theorem seg_byte (h : RunSeg Z σ m σ' m') {q : BitVec 64} (hq : ¬ HeapByte Z σ m q) :
    m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q :=
  ⟨h.same q hq, fun ho => hq (h.own q ho), fun b hb hx => hq (h.live b hb q hx)⟩

/-- **The layout's placements at 2656**: `len` entries at `p` in one live heap block, off the stack of the calls, and
not one of the trace's blocks `bs`. Its writer is `layout_of`'s contract. -/
structure PlacementsAt (S : Nat) (σ : RtState) (bs : List (BitVec 64 × Nat)) (p : BitVec 64) (len : Nat)
    (m : MachineData) : Prop where
  block : ∃ cap, len ≤ cap ∧ (p, 24 * cap) ∈ σ.live ∧ (p, 24 * cap) ∉ bs ∧ OffStack m S p (24 * cap)
  ptrW : WordAt m.dmem (frameAt m 1976) 8 p.toNat
  lenW : WordAt m.dmem (frameAt m 1984) 8 len

omit [Kraken.Labels] in
theorem bytesAt_flatMap {d : DataMem} : ∀ (ws : List UInt64) (a : BitVec 64),
    (∀ j (h : j < ws.length), BytesAt d (a + BitVec.ofNat 64 (8 * j)) (wordBytes ws[j])) →
    BytesAt d a (ws.flatMap wordBytes)
  | [], _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | w :: ws, a, h => by
    rw [List.flatMap_cons]
    refine ProverAsm.Commit.X64.Finish.bytesAt_append ?_ (bytesAt_flatMap ws _ fun j hj => ?_)
    · have h0 := h 0 (Nat.succ_pos _)
      rwa [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a] at h0
    · have h1 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [show (wordBytes w).length = 8 by simp [wordBytes], BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 + 8 * j = 8 * (j + 1) by omega]
      exact h1

omit [Kraken.Labels] in
/-- **The public input's 48 bytes** from its six words. -/
theorem pi_bytes {d : DataMem} {w : BitVec 64} {p : PublicInput} (hm : Mapped d w 48)
    (h : ∀ j < 6, fieldOf d w j = (ProverAsm.Statement.publicInputWords p).getD j 0) :
    BytesAt d w (piBytes (publicInputDigest p)) := by
  have hw : (piWords (publicInputDigest p)).map UInt64.toNat = ProverAsm.Statement.publicInputWords p := by
    simp [piWords, publicInputDigest, ProverAsm.Statement.publicInputWords, ProverAsm.Statement.limbWords,
      PublicInput.word0, PublicInput.word1]
  refine bytesAt_flatMap _ _ fun j hj => ?_
  have hj6 : j < 6 := hj
  have hv : fieldOf d w j = ((piWords (publicInputDigest p))[j]).toNat := by
    rw [h j hj6, ← hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  have hu : WordAt d (w + BitVec.ofNat 64 (8 * j)) 8 ((piWords (publicInputDigest p))[j]).toNat :=
    ⟨fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega), hv⟩
  have := (ProverAsm.Bus.X64.usizeAt_of_wordAt hu (UInt64.toNat_lt _)).2
  rwa [show ∀ v : UInt64, v.toNat.toUInt64 = v from fun v => UInt64.ofNat_toNat] at this

omit [Kraken.Labels] in
/-- **The IV** in a program's 216 bytes. -/
theorem iv_bytes {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    (h : shimRepr.programAt d a p bl) : BytesAt d (a + 184#64) (KeccakHash.digestBytes
      (LeanVM.Protocol.Verifier.fiatShamirIv (p.stacked.map ProverAsm.Model.Shim.kOf).toList)) := by
  obtain ⟨⟨bs, hlen, hb, hp⟩, -⟩ := h
  have hd : bs.drop 184 = _ := hp.2.2.2.2.2.2.2.2
  rw [← hd]
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, show a + 184#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (184 + i) from at_add a 184 i]
  exact hb _ (by omega)

/-- A byte of the calls' stack with the return address is of the stack or of the frame. -/
theorem scratchRet_cases {pool wp cell : BitVec 64} {T : Nat} {rs ro : List (BitVec 64 × Nat)}
    (hstk : StackOk m S) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {q : BitVec 64}
    (hq : scratchRet m S q) : scratch m S q ∨ Fragment.InFrag m 2888 q := by
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hsub := Fragment.sub_toNat hS0
  unfold scratchRet at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hq
  by_cases hlt : q.toNat < (rspOf m).toNat
  · left
    unfold scratch
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · exact .inr (hF.inFrag_iff.mpr ⟨by omega, by omega⟩)

/-- **`LateIn` at 2656.** `me` is Prove's entry, and `hH` says that the image's bytes are as there and off all that the
code writes. `mp` is `prove_execution`'s entry with the runtime at `σp`, and `hsp` is the run from there to 2656, for a
memory `Zp` that the prover's code writes: it has the stack of 2656 with the frame, and no byte of the program and of
the public input.

Open premise: `hpl`, from the layout's contract. -/
theorem lateIn_of_run {σe σp : RtState} {me mp : MachineData} {Zp : BitVec 64 → Prop} {rt : Runtime}
    {pool wp cell : BitVec 64} {T : Nat} {rs ro : List (BitVec 64 × Nat)} {p : BitVec 64} {len : Nat} {x : PublicInput}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    (h : CallImage proveImage σe tb off n unit R buf cap me) (hH : HeldTo me S σ T sc m)
    (hsp : RunSeg Zp σp mp σ m) (hstp : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) q → Zp q)
    (hprog : shimRepr.programAt mp.dmem (reg mp .rsi) program bl)
    (hpi : ∀ j < 6, fieldOf mp.dmem (reg mp .r8) j = (ProverAsm.Statement.publicInputWords x).getD j 0)
    (hobj : ∀ r ∈ [(reg mp .rsi, 216), (reg mp .r8, 48)], Mapped mp.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → ¬ HeapByte Zp σp mp q)
    (hRt : RtPre rt S σ m) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (hS : 8 ≤ S)
    (hbp : reg m .rbp = reg mp .rsi) (hw : WordAt m.dmem (frameAt m 472) 8 (reg mp .r8).toNat)
    (hbs : ∀ b ∈ bs, b ∈ σ.live) (hpl : PlacementsAt S σ bs p len m) :
    LateIn S σ bs (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
      (publicInputDigest x) p len (reg mp .r8) m := by
  have hstk := hRt.1
  have hS0 := hstk.1
  obtain ⟨hnwS, hscr⟩ := stack_frame hS0 hF.2.1
  have hfr0 : ∀ q, InRange (rspOf m) 2888 q → Fragment.InFrag m 2888 q := fun q hq =>
    hF.inFrag_slot (o := 0) (n := 2888) (Nat.le_refl _) (by
      rwa [show ProverAsm.Statement.Commit.off (rspOf m) 0 = rspOf m from BitVec.add_zero _])
  -- a region of the image
  have hE : ∀ {r : BitVec 64 × Nat}, r ∈ proveImage.fixed → ∀ q, InRange r.1 r.2 q → FixedByte q := fun hr _ hq =>
    ⟨_, hr, hq⟩
  have hC : ∀ c ∈ sizeConsts, ((Kraken.label! c.1).toBitVec, c.2.length) ∈ proveImage.fixed := fun c hc =>
    table_fixed (sizeConsts_mem c hc)
  -- the program's and the public input's bytes
  have hsub2 : ∀ r ∈ [(ivAddr m, digestSize), (reg mp .r8, 48)], ∀ q, InRange r.1 r.2 q →
      ∃ r' ∈ [(reg mp .rsi, 216), (reg mp .r8, 48)], InRange r'.1 r'.2 q := fun r hr q hq => by
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨_, List.mem_cons_self, ?_⟩
      have hn := (hobj _ List.mem_cons_self).2.1
      have ha : ivAddr m = reg mp .rsi + 184#64 := by show reg m .rbp + _ = _; rw [hbp]
      unfold NoWrap at hn
      dsimp only at hn hq ⊢
      rw [ha] at hq
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      have hi : i < 32 := hi
      rw [show reg mp .rsi + 184#64 + BitVec.ofNat 64 i = reg mp .rsi + BitVec.ofNat 64 (184 + i) from at_add _ 184 i]
      exact Runtime.inRange_add (by omega)
    · exact ⟨r, List.mem_cons_of_mem _ hr, hq⟩
  have hP : ∀ r ∈ [(ivAddr m, digestSize), (reg mp .r8, 48)], ∀ q, InRange r.1 r.2 q → ¬ HeapByte Zp σp mp q :=
    fun r hr q hq => let ⟨r', hr', hx⟩ := hsub2 r hr q hq; (hobj r' hr').2.2 q hx
  have hnwP : ∀ r ∈ [(ivAddr m, digestSize), (reg mp .r8, 48)], NoWrap r.1 r.2 := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · have hn := (hobj _ List.mem_cons_self).2.1
      show NoWrap (reg m .rbp + 184#64) 32
      unfold NoWrap at hn ⊢
      dsimp only at hn
      rw [hbp, BitVec.toNat_add, show (184#64).toNat = 184 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    · obtain rfl := List.mem_singleton.mp hr
      exact (hobj _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  have hposP : ∀ r ∈ [(ivAddr m, digestSize), (reg mp .r8, 48)], 0 < r.2 := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact show 0 < 32 by decide
    · exact show 0 < 48 by decide
  obtain ⟨cp, hlen, hbl, hnb, hos⟩ := hpl.block
  have hbm := hRt.2.2.1.2.2 _ hbl
  have hle : 24 * len ≤ 24 * cp := Nat.mul_le_mul_left 24 hlen
  have hin : ∀ q, InRange p (24 * len) q → InRange p (24 * cp) q := fun q hq => Nat.lt_of_lt_of_le hq hle
  have hbyteP : ∀ {a : BitVec 64} {b : List UInt8}, (∀ q, InRange a b.length q → ¬ HeapByte Zp σp mp q) →
      BytesAt mp.dmem a b → BytesAt m.dmem a b := fun hn hb i hi =>
    (seg_byte hsp (hn _ (Runtime.inRange_add hi))).1.trans (hb i hi)
  have hloff : ∀ {Z' : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData}, RunSeg Z' σ1 m1 σ m →
      (∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) q → Z' q) → ∀ q, ¬ HeapByte Z' σ1 m1 q →
      ¬ σ.own q ∧ ¬ InRegions bs q ∧ ¬ scratchRet m S q := fun hseg hst q hq =>
    ⟨(seg_byte hseg hq).2.1, fun ⟨b, hb, hx⟩ => (seg_byte hseg hq).2.2 b (hbs b hb) hx,
      fun hx => hq (.inr (.inr (.inr (hst q (hscr q hx)))))⟩
  refine {
    size := {
      noWrap := hF.2.1
      frame := fun i hi => ?_
      ptrW := hpl.ptrW
      lenW := hpl.lenW
      inputW := hw
      itemsNoWrap := Nat.le_trans (Nat.add_le_add_left hle _) hbm.2.1
      items := fun i hi => hbm.1 i (by omega)
      itemsApart := ?_
      consts := fun c hc => ⟨fun i hi => ?_, h.link.noWrap _ (List.mem_append_left _ (hC c hc)),
        Fragment.apart_of_disjoint (sizeConsts_pos c hc) (by decide)
          (h.link.noWrap _ (List.mem_append_left _ (hC c hc))) hF.2.1 fun q hq hx =>
            (hH.stack q (hE (hC c hc) q hq)).2 (hfr0 q hx)⟩
      align := h.link.align _ sizeConst_align }
    iv := ?_
    pi := ?_
    noWrap := hnwP
    apart := fun r hr => Fragment.apart_of_disjoint (hposP r hr) (by omega) (hnwP r hr) hnwS fun q hq hx =>
      hP r hr q hq (.inr (.inr (.inr (hstp q hx))))
    off := fun q ⟨r, hr, hq⟩ => ?_ }
  · have h1 : Fragment.InFrag m 2888 (rspOf m + BitVec.ofNat 64 i) := by
      have := Runtime.inRange_add (a := Fragment.fragBase m) (show i + 8 < 2888 + 8 by omega)
      rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at this
    exact hF.isSome hstk hS h1
  · have hap := hF.stackOffLive _ hbl
    have hfb := Fragment.fragBase_toNat hF.1
    have h8 := hF.1
    unfold Apart at hap ⊢
    dsimp only at hap
    omega
  · exact (hH.same _ (hE (hC c hc) _ (Runtime.inRange_add hi))).trans
      ((h.file.table _ (sizeConsts_mem c hc)).1 i hi)
  · have ha : ivAddr m = reg mp .rsi + 184#64 := by show reg m .rbp + _ = _; rw [hbp]
    refine hbyteP (fun q hq => ?_) (ha ▸ iv_bytes hprog)
    rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at hq
    exact hP _ List.mem_cons_self q hq
  · refine hbyteP (fun q hq => ?_) (pi_bytes (hobj _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 hpi)
    rw [piBytes_len] at hq
    exact hP _ (List.mem_cons_of_mem _ List.mem_cons_self) q hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · have hq := hin q hq
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      refine ⟨hRt.2.2.1.1 _ hbl i hi, fun ⟨b, hb, hx⟩ => ?_, fun hx => ?_⟩
      · have hap := @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hRt.2.2.1.2.1 _ hbl _ (hbs b hb)
          fun he => hnb (he ▸ hb)
        exact Fragment.not_apart hbm.2.1 (hRt.2.2.1.2.2 b (hbs b hb)).2.1 hq hx hap
      · exact Fragment.not_scratchRet_of_offStack hstk hos hq hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hloff hsp hstp q (hP _ List.mem_cons_self q hq)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hloff hsp hstp q (hP _ (List.mem_cons_of_mem _ List.mem_cons_self) q hq)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
          have hf := hE (hC c hc) q hq
          exact ⟨(hH.heap q hf).1, fun ⟨b, hb, hx⟩ => (hH.heap q hf).2 b (hbs b hb) hx, fun hx =>
            (scratchRet_cases hstk hF hx).elim (hH.stack q hf).1 (hH.stack q hf).2⟩

end

end

#guard_axioms lateRo_fixed
#guard_axioms stat_of_new
#guard_axioms iv_bytes
#guard_axioms pi_bytes
#guard_axioms lateIn_of_run

end ProverAsm.Contract.Prove.EntryImage
