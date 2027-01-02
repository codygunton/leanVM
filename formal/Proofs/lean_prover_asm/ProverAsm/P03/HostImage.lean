import ProverAsm.P03Rec.Library
import ProverAsm.P03.Cert
import ProverX64V3Clmul.Runtime.Threads.Design.X64

/-!
# The image at the recorded host

`HostImage` (`Design/X64.lean`) is the bytes of the host's sections (`Host.secs`) but those that start at an entry of
its library. At the recorded host, `mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp`, the
sections are the certificate's pieces with a byte (`pieces`: the prover's functions, the tables, and `Xs`: the GOT
slots, each static of `.data` and `.bss`, the paddings, the `__tls_get_addr` stub) and the library's one-byte
placeholders (`lib`), one at each of its entries. For a library whose entries are exactly the starts of `lib`'s
sections (`LibEntry lib`, as `mkX64HostLib` has it):

- `hostImage_iff`: **the image is exactly the pieces' bytes**;
- `pieces_count`, `pieces_total`, `pieces_apart`, `pieces_low`: 3665 pieces, 1320896 bytes, no two meeting, all below
  `0x1a6da8`, the end of `.bss`, so far from `2 ^ 64`;
- `pieces_alloc`: each piece lies inside one allocated section of the file, but `[0, 16)`, the thread-locals'
  `@TLSLD` labels, below any mapping;
- `pieces_tdata`: no piece is in `.tdata`, so no byte of the thread-locals' template is in the image (`.tbss` has no
  address of its own: it starts where `.init_array` does);
- `statics_image`: each static the pool's threads use (`POOL`, `TOPOLOGY`, std's `DTORS` key and `ThreadId` counter,
  the GOT slots of the library's functions that the pool and the start call) is a piece, so in the image.

For every library (`hostImage_low`): the image lies below `0x1a6da8` or at `2 ^ 40` and above, so

- `block_off`: the 1 GB block at `2 ^ 30` has no byte of the image: a library with that block live meets
  `AllocCalls`' `Img`;
- `mine_sub`: `Mine` is thread 0's stack, thread-locals and `errno` word, its held blocks, and the image: not all of
  memory.

The sections of the file (`allocSecs`) are read off its section headers (`readelf -SW`, the file of sha256
`f5710578a8cac068e1d632c11b236f84fdb28d48784f6c2b245cc6b283c4aa8e`), as numbers written here: a piece outside them
fails `pieces_alloc`, not the image's definition.
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Recorded

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.P02CertSrc _root_.Cert Wave.L ProverAsm.Threads.X64

/-- **The certificate's pieces with a byte**: its functions, its tables and the sections `Xs`. -/
noncomputable def pieces : List (FlatSec Instr ConstExpr) :=
  ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs).filter fun s ↦ 0 < s.byteLen

/-- The allocated sections of the file (address, size), from `.interp` to `.bss`, as its section headers give them. -/
def allocSecs : List (Nat × Nat) :=
  [(0x350, 0x1c), (0x370, 0x30), (0x3a0, 0x720), (0xac0, 0x462), (0xf22, 0x98), (0xfc0, 0x130), (0x10f0, 0x9cc0),
   (0xadb0, 0xd8), (0xb000, 0x17), (0xb020, 0xa0), (0xb0c0, 0x18), (0xb0e0, 0x168226), (0x173308, 0x9),
   (0x174000, 0xf771), (0x183774, 0x263c), (0x185db0, 0x10218), (0x195fc8, 0x698c), (0x19c958, 0x20),
   (0x19c978, 0x20), (0x19d760, 0x58), (0x19d7b8, 0x10), (0x19d7c8, 0x8), (0x19d7d0, 0x83a0), (0x1a5b70, 0x220),
   (0x1a5d90, 0x270), (0x1a6000, 0xd18), (0x1a6d18, 0x90)]

/-- The end of `.bss`: no piece reaches past it. -/
def imageEnd : Nat := 0x1a6da8

theorem pieces_count : pieces.length = 3665 := by
  decide +kernel

theorem pieces_total : (pieces.map (·.byteLen)).sum = 1320896 := by
  decide +kernel

/-- The host's sections with the library are the certificate's and then the library's. -/
theorem raw_lib : (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) =
    (layOf fs ts).rawSectionsExt (specOf fs ts) Xs ++ lib := by
  simp only [X64ElfLayout.rawSectionsExt, List.append_assoc]

theorem pieces_low_b : pieces.all (fun s ↦ s.vaddr + s.byteLen ≤ imageEnd) = true := by
  decide +kernel

theorem pieces_low {s : FlatSec Instr ConstExpr} (hs : s ∈ pieces) : s.vaddr + s.byteLen ≤ imageEnd :=
  of_decide_eq_true (List.all_eq_true.mp pieces_low_b s hs)

theorem pieces_alloc : pieces.all (fun s ↦ (s.vaddr == 0 && s.byteLen == 16) ||
    allocSecs.any fun a ↦ a.1 ≤ s.vaddr && s.vaddr + s.byteLen ≤ a.1 + a.2) = true := by
  decide +kernel

theorem pieces_tdata : pieces.all (fun s ↦ s.vaddr + s.byteLen ≤ 0x19d760 || 0x19d7b8 ≤ s.vaddr) = true := by
  decide +kernel

/-- No two pieces meet: from the layout's check (`structuralOkExt_pairwise`). -/
theorem pieces_apart : pieces.Pairwise fun s t ↦ s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr := by
  have hp := X64ElfLayout.structuralOkExt_pairwise lib_layout
  unfold X64ElfLayout.rawSectionsExt at hp
  rw [← List.append_assoc] at hp
  exact ((List.pairwise_append.mp hp).1).filter _

/-- **The statics the pool's threads use**, each with its width: the start's (`startStatics`: `ThreadId`'s counter,
std's `DTORS` key, the guard pages' locks), `TOPOLOGY`, `POOL`, and the GOT slots of the library's functions that
the runtime and the pool's threads call (`runtimeSyms`, `threadSyms`). -/
def threadStatics : List (Label × Nat) :=
  startStatics ++ [(topologyLabel, 24), (poolLabel, 16)] ++
    (runtimeSyms ++ threadSyms).map fun l ↦ (l ++ "@GOTPCREL", 8)

/-- The section starts with the label `l`. -/
def headIs (l : Label) (s : FlatSec Instr ConstExpr) : Bool :=
  match s.prog with
  | .label l' :: _ => l' == l
  | _ => false

theorem statics_piece_b : threadStatics.all (fun e ↦ pieces.any fun s ↦ headIs e.1 s && e.2 ≤ s.byteLen) = true := by
  decide +kernel

/-- **The file binds every symbol at load time** (full RELRO): its dynamic section asks for immediate binding
(`bindsNow`: `DT_FLAGS` = `DF_BIND_NOW`, `DT_FLAGS_1` with `DF_1_NOW`), as the certificate's parse of its bytes gives
(`LinkedFileFacts.dynamic`). So the loader fills the GOT slots before the program runs, and `_dl_fixup` never writes
one: the GOT slots are in the image, and no library call writes them (`Img` and `frame`). -/
theorem bind_now {bs : ByteArray} (hb : bs = img S.C.t S.C.n) :
    ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → f.bindsNow = true :=
  fun f h ↦ ((linked_file hb).dynamic f h).2.1

theorem lib_high_b : lib.all (fun s ↦ 2 ^ 40 ≤ s.vaddr && s.vaddr + s.byteLen < 2 ^ 64) = true := by
  decide +kernel

theorem lib_high {s : FlatSec Instr ConstExpr} (hs : s ∈ lib) : 2 ^ 40 ≤ s.vaddr ∧ s.vaddr + s.byteLen < 2 ^ 64 := by
  have := List.all_eq_true.mp lib_high_b s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

section
variable {Lb : HostLib ((layOf fs ts).flatProgExt (specOf fs ts) (Xs ++ lib))
  (((layOf fs ts).flatLayoutExt (specOf fs ts) (Xs ++ lib)).toLayout _)} {Rf : Prop} {tp : UInt64}

/-- **The recorded host's sections** are the pieces and the library's sections, each as its address and length. -/
theorem secs_mem {x : Nat × Nat} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    x ∈ Host.secs ↔ ∃ s ∈ pieces ++ lib.filter (fun s ↦ 0 < s.byteLen), x = (s.vaddr, s.byteLen) := by
  show x ∈ flatSecRanges _ ↔ _
  unfold flatSecRanges X64ElfLayout.sortedSectionsExt
  rw [raw_lib]
  simp only [pieces, List.mem_map, List.mem_filter, mem_sortByVaddr, List.mem_append]
  constructor
  · rintro ⟨s, ⟨hs, hb⟩, rfl⟩
    exact ⟨s, hs.imp (fun h ↦ ⟨h, hb⟩) fun h ↦ ⟨h, hb⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hb⟩ | ⟨hs, hb⟩, rfl⟩
    · exact ⟨s, ⟨.inl hs, hb⟩, rfl⟩
    · exact ⟨s, ⟨.inr hs, hb⟩, rfl⟩

private theorem inRange_toNat {a n : Nat} {q : BitVec 64} (h : a + n < 2 ^ 64)
    (hq : InRange (BitVec.ofNat 64 a) n q) : a ≤ q.toNat ∧ q.toNat < a + n := by
  unfold InRange at hq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hq
  have hq' := q.isLt
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)] at hq
  by_cases hle : a ≤ q.toNat
  · rw [show 2 ^ 64 - a + q.toNat = q.toNat - a + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hq
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hq
    omega

private theorem inRange_of_toNat {a n : Nat} {q : BitVec 64} (h : a + n < 2 ^ 64)
    (h1 : a ≤ q.toNat) (h2 : q.toNat < a + n) : InRange (BitVec.ofNat 64 a) n q := by
  unfold InRange
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    show 2 ^ 64 - a + q.toNat = q.toNat - a + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **For every library, the image lies below the end of `.bss` or at `2 ^ 40` and above** (the library's
placeholders, if its entries leave them in). -/
theorem hostImage_low {q : BitVec 64} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    HostImage q → q.toNat < imageEnd ∨ 2 ^ 40 ≤ q.toNat := by
  rintro ⟨x, hx, -, hq⟩
  obtain ⟨s, hs, rfl⟩ := secs_mem.mp hx
  rcases List.mem_append.mp hs with hs | hs
  · have := pieces_low hs
    have := inRange_toNat (by unfold imageEnd at *; omega) hq
    omega
  · have := lib_high (List.mem_filter.mp hs).1
    have := inRange_toNat this.2 hq
    omega

/-- **No piece starts at an entry of the library** whose entries are the starts of its sections: the pieces lie below
`imageEnd`, the library at `2 ^ 40` and above. -/
theorem piece_not_entry (hE : ∀ a, Lb.entry a ↔ LibEntry lib a) {s : FlatSec Instr ConstExpr} (hs : s ∈ pieces) :
    ¬ Lb.entry (Int64.ofNat s.vaddr) := fun he ↦ by
  obtain ⟨t, ht, e⟩ := (hE _).mp he
  have h1 := pieces_low hs
  have h2 := lib_high ht
  have := congrArg (fun a : Int64 ↦ a.toBitVec.toNat) e
  simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by unfold imageEnd at h1; omega), Nat.mod_eq_of_lt (by omega)] at this
  unfold imageEnd at h1
  omega

/-- **The image is exactly the pieces' bytes** when the library's entries are the starts of its sections. -/
theorem hostImage_iff (hE : ∀ a, Lb.entry a ↔ LibEntry lib a) {q : BitVec 64} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    HostImage q ↔ ∃ s ∈ pieces, InRange (BitVec.ofNat 64 s.vaddr) s.byteLen q := by
  constructor
  · rintro ⟨x, hx, hn, hq⟩
    obtain ⟨s, hs, rfl⟩ := secs_mem.mp hx
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨s, hs, hq⟩
    · exact absurd ((hE _).mpr ⟨s, (List.mem_filter.mp hs).1, rfl⟩) hn
  · rintro ⟨s, hs, hq⟩
    exact ⟨(s.vaddr, s.byteLen), secs_mem.mpr ⟨s, List.mem_append_left _ hs, rfl⟩, piece_not_entry hE hs, hq⟩

private theorem insert_perm (s : FlatSec Instr ConstExpr) : ∀ l, (insertByVaddr s l).Perm (s :: l)
  | [] => .refl _
  | x :: xs => by
    unfold insertByVaddr
    split
    · exact .refl _
    · exact ((insert_perm s xs).cons x).trans (.swap s x xs)

private theorem sort_perm : ∀ l : List (FlatSec Instr ConstExpr), (sortByVaddr l).Perm l
  | [] => .refl _
  | s :: ss => (insert_perm s _).trans ((sort_perm ss).cons s)

theorem lib_pos_b : lib.all (fun s ↦ 0 < s.byteLen) = true := by
  decide +kernel

/-- **The recorded host's sections are the pieces and the library's sections**, in some order. -/
theorem secs_perm :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    Host.secs.Perm ((pieces ++ lib).map fun s ↦ (s.vaddr, s.byteLen)) := by
  show (flatSecRanges _).Perm _
  unfold flatSecRanges X64ElfLayout.sortedSectionsExt
  refine (((sort_perm _).filter _).map _).trans (.of_eq ?_)
  rw [raw_lib, List.filter_append,
    (List.filter_eq_self (l := lib)).mpr fun s hs ↦ by simpa using List.all_eq_true.mp lib_pos_b s hs, pieces]

open Classical in
/-- **The filter keeps the 3665 pieces and drops exactly the library's sections**: of the host's
`pieces.length + lib.length` sections, those that start at no entry of the library are the pieces. -/
theorem secs_count (hE : ∀ a, Lb.entry a ↔ LibEntry lib a) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    (Host.secs.filter fun x ↦ ¬ Lb.entry (Int64.ofNat x.1)).length = 3665 ∧
      Host.secs.length = 3665 + lib.length := by
  have hp := secs_perm (Lb := Lb) (Rf := Rf) (tp := tp)
  refine ⟨?_, by rw [hp.length_eq, List.length_map, List.length_append, pieces_count]⟩
  rw [(hp.filter _).length_eq, List.map_append, List.filter_append,
    List.filter_eq_self.mpr fun x hx ↦ ?_, List.filter_eq_nil_iff.mpr fun x hx ↦ ?_, List.append_nil,
    List.length_map, pieces_count]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    simpa using (hE _).mpr ⟨s, hs, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    simpa using piece_not_entry hE hs

/-- **Each static the pool's threads use is in the image**: its `w` bytes from its label, a piece of the certificate
(`threadStatics`). So the library owns none of them in a state in order (`AllocCalls`' `Img`). -/
theorem statics_image (hE : ∀ a, Lb.entry a ↔ LibEntry lib a) {l : Label} {w : Nat} (hl : (l, w) ∈ threadStatics)
    {i : Nat} (hi : i < w) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    HostImage ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) := by
  let _ : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  obtain ⟨s, hs, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp statics_piece_b _ hl)
  obtain ⟨hh, hw⟩ := Bool.and_eq_true_iff.mp e
  have hw : w ≤ s.byteLen := of_decide_eq_true hw
  obtain ⟨rest, hp⟩ : ∃ rest, s.prog = .label l :: rest := by
    unfold headIs at hh
    split at hh
    · next l' rest h => exact ⟨rest, by rw [h, beq_iff_eq.mp hh]⟩
    · exact absurd hh Bool.false_ne_true
  have hraw : s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) := by
    rw [raw_lib]
    exact List.mem_append_left _ (List.mem_filter.mp hs).1
  have ha : Kraken.label! l = Int64.ofNat s.vaddr := X64ElfLayout.structuralOkExt_label lib_layout hraw hp
  refine (hostImage_iff hE).mpr ⟨s, hs, ?_⟩
  rw [ha, Int64.toBitVec_ofNat']
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := pieces_low hs
  unfold imageEnd at this
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The 1 GB block at `2 ^ 30` holds no byte of the image**, whatever the library. -/
theorem block_off {i : Nat} (hi : i < 2 ^ 30) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    ¬ HostImage (0x40000000#64 + BitVec.ofNat 64 i) := fun h ↦ by
  have := hostImage_low h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  unfold imageEnd at this
  omega

/-- **`Mine` is not all of memory**: thread 0's stack, thread-locals and `errno` word, its held blocks, and the image
below the end of `.bss` or at `2 ^ 40` and above. -/
theorem mine_sub {L : PoolLayout} {H : List (BitVec 64 × Nat)} {q : BitVec 64} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    Mine L H q → InRange (L.stack 0).1 (L.stack 0).2 q ∨ InRange (L.tls 0).1 (L.tls 0).2 q ∨
      InRange ((L.tls 0).1 + L.errnoOff) 4 q ∨ (∃ b ∈ H, InRange b.1 b.2 q) ∨ q.toNat < imageEnd ∨
      2 ^ 40 ≤ q.toNat := by
  rintro ⟨h | h | h | h | h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr (hostImage_low h))))
  · exact .inr (.inr (.inr (.inl h)))

end

end ProverAsm.P03.Recorded
