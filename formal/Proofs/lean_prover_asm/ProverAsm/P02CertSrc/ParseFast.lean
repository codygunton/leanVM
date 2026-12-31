import ProverAsm.P02CertSrc.TableFast
import ProverAsm.Runtime.X64.Decoder.Parse
import ProverAsm.Runtime.X64.Decoder.Reader
import ProverAsm.Heavy

/-!
# `parse` with search trees

`Wit`: what the parser gives on a file, as literals, with the offsets of its tables. `parse_fast`: from the tests on the tree, the parser accepts
the file, and `C` and `N` stand for its result (`NameTab`), so `imageOk_of_fast` holds for it. The tests are:

- `headOk`: the headers, the sections and the dynamic entries;
- `symT`, `dynT`, `relT`: the tables, which can be cut;
- `hd`: the walk of the dynamic section with the tables left open, so the kernel does not read them again;
- `tabOk` and three equations: the frame, the relocations' tree and the imports of the literals.
-/

namespace ProverAsm.Runtime.X64.ParseFast

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness ProverAsm.Runtime.X64

/-- The parser's result in literals: the headers; the sections `l1`, `.symtab`, `l2`; the names' section and `.symtab`'s strings; the dynamic
entries; `.dynsym` at `oY` with the strings at `sO`; the two relocation tables at `oD` and `oP`. -/
structure Wit where
  eh : Ehdr
  ph : List Phdr
  l1 : List Shdr
  sec : Shdr
  l2 : List Shdr
  str : Shdr
  sym : Shdr
  es : List (UInt64 × UInt64)
  D : List DSym
  oY : Nat
  sO : Nat
  sS : Nat
  rD : List Rela
  oD : Nat
  rP : List Rela
  oP : Nat

namespace Wit

def raw (W : Wit) : List Shdr := W.l1 ++ W.sec :: W.l2

/-- The symbols in `.symtab`. -/
def cnt (W : Wit) : Nat := W.sec.shSize / 24

end Wit

noncomputable def entsOk (r : Rd) (ph : List Phdr) (es : List (UInt64 × UInt64)) : Bool :=
  match ph.find? (·.pType == PT_DYNAMIC) with
  | some p => okEq (P.parseDynEntriesAux r p.pOffset (p.pFilesz / 16) 0 []) es
  | none => false

noncomputable def headOk (t : NatTree) (n : Nat) (W : Wit) : Bool :=
  okEq (P.parseEhdr (win t n)) W.eh &&
  ((W.eh.eType == ET_EXEC || W.eh.eType == ET_DYN) && Nat.blt 0 W.eh.eShnum && Nat.ble 56 W.eh.ePhentsize &&
    Nat.ble (W.eh.ePhoff + W.eh.ePhnum * W.eh.ePhentsize) (win t n).size && Nat.ble 64 W.eh.eShentsize &&
    Nat.ble (W.eh.eShoff + W.eh.eShnum * W.eh.eShentsize) (win t n).size) &&
  okEq (P.parsePhdrsAux (win t n) W.eh.ePhoff W.eh.ePhentsize W.eh.ePhnum 0 []) W.ph &&
  okEq (P.parseShdrsAux (win t n) W.eh.eShoff W.eh.eShentsize W.eh.eShnum 0 []) W.raw &&
  decide (W.raw[W.eh.eShstrndx]? = some W.str) &&
  W.l1.all (fun s => s.shType != SHT_SYMTAB) && W.l2.all (fun s => s.shType != SHT_SYMTAB) && W.sec.shType == SHT_SYMTAB &&
  decide (W.raw[W.sec.shLink]? = some W.sym) &&
  Nat.ble (W.sec.shOffset + W.sec.shSize) n && Nat.ble (W.sym.shOffset + W.sym.shSize) n &&
  Nat.ble (W.oY + W.D.length * 24) n && Nat.ble (W.oD + W.rD.length * 24) n && Nat.ble (W.oP + W.rP.length * 24) n &&
  entsOk (win t n) W.ph W.es

/-- `frameOf`, from the program headers. -/
def frameP (ph : List Phdr) : Frm where
  segs := (ph.filter fun p => p.pType == PT_LOAD).map segOf
  rel := match ph.filter fun p => p.pType == PT_GNU_RELRO with
    | [p] => some (p.pVaddr, p.pVaddr + p.pMemsz)
    | _ => none
  dyn := (ph.filter fun p => p.pType == PT_DYNAMIC).map fun p => (p.pVaddr, p.pVaddr + p.pMemsz)

def nowOk (es : List (UInt64 × UInt64)) : Bool :=
  es.any fun (tag, val) => tag == DT_BIND_NOW || (tag == DT_FLAGS && (val &&& DF_BIND_NOW) != 0) ||
    (tag == DT_FLAGS_1 && (val &&& DF_1_NOW) != 0)

/-- `tlsBlock`, from its parts. -/
def tlsB (r : Rd) (eh : Ehdr) (ph : List Phdr) (es : Option (List (UInt64 × UInt64))) : Option Nat :=
  match (List.range ph.length).filter fun i => ph[i]?.any (·.pType == 7) with
  | [i] => do
    let p ← ph[i]?
    let al := (← r.u64 (eh.ePhoff + eh.ePhentsize * i + 48)).toNat
    let k := if al ≤ 1 then p.pMemsz else (p.pMemsz + al - 1) / al * al
    let exe := eh.eType == ET_EXEC || eh.eType == ET_DYN && es.any (·.any fun e =>
      e.1 == DT_FLAGS_1 && e.2 &&& DF_1_PIE != 0)
    if (exe && (Nat.ble al 1 || al &&& (al - 1) == 0 && p.pVaddr % al == 0) && Nat.ble p.pFilesz p.pMemsz &&
        Nat.blt k (2 ^ 31)) = true then some k else none
  | _ => none

/-- `impRows`, from the literal symbols. -/
def impsK (rl : List Rela) (D : List DSym) : List Imp :=
  rl.filterMap fun r => if r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT then
    (D[r.symIdx.toNat]?).map fun s => ⟨s.key, s.shndx, r.offset, r.addend.toBitVec.toNat⟩ else none

def tabOk (C : Ctx) (N : Names) (W : Wit) : Bool :=
  C.rels.wf && (W.rD ++ W.rP).all (fun x => relaWidth W.eh.eMachine [] x == some 8) && nowOk W.es && W.eh.eType == ET_DYN &&
  W.ph.any (·.pType == PT_INTERP) &&
  (match W.ph.filter (·.pType == 7) with
    | [p] => Nat.beq p.pMemsz N.tlsLen
    | _ => false) &&
  tlsB (win C.t C.n) W.eh W.ph (some W.es) == some N.tlsBlk &&
  Nat.beq N.M.count W.cnt && (N.M.sorted 0).isSome && Nat.ble W.cnt 65536

theorem width_any {m : UInt16} {r : Rela} (h : relaWidth m [] r = some 8) (ds : List NativeRustc.Binary.Elf64.Sym) : relaWidth m ds r = some 8 := by
  unfold relaWidth at h ⊢
  dsimp only at h ⊢
  rw [List.getElem?_nil, Option.map_none] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · (simp_all; exact h)
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · (simp_all; exact h)
    · cases h

theorem tlsB_eq (f : File) : tlsBlock f = tlsB (Rd.of f.bytes) f.ehdr f.phdrs f.dynEntries := rfl

theorem imps_eq {f : File} {D : List DSym} (h : f.dynsym.map dsymOf = D) : impRows f = impsK f.relas D := by
  subst h
  unfold impRows impsK
  refine congrArg (List.filterMap · f.relas) (funext fun r => ?_)
  unfold impRow
  rw [List.getElem?_map, Option.map_map]
  rfl

/-- **The parser accepts the file, and `C` and `N` stand for its result.** -/
theorem parse_fast {C : Ctx} {N : Names} (W : Wit) (h1 : headOk C.t C.n W = true)
    (hS : symT C.t C.n W.sec.shOffset W.sym.shOffset W.sym.shSize N.M W.cnt 0 = true)
    (hY : dynT C.t C.n W.oY W.sO W.sS W.D 0 = true) (hD : relT C.t W.oD W.rD 0 = true) (hP : relT C.t W.oP W.rP 0 = true)
    (hd : ∀ ds rD rP, dynW (win C.t C.n) (relO (win C.t C.n) W.oD W.rD.length W.oP W.rP.length rD rP)
      (symO (win C.t C.n) W.oY W.sO W.sS W.D.length ds) W.eh W.ph (named (win C.t C.n) W.raw W.str) = .ok (ds, rD ++ rP))
    (ht : tabOk C N W = true) (e1 : frameP W.ph = C.frm) (e2 : C.rels.list = W.rD ++ W.rP) (e3 : impsK (W.rD ++ W.rP) W.D = N.imps) :
    ∃ f, NativeRustc.Binary.Elf64.parse (img C.t C.n) = .ok f ∧ NameTab f C N ∧ f.phdrs = W.ph ∧ f.ehdr = W.eh := by
  have hr := img_rd C.t C.n
  simp only [headOk, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h1
  have b1 := Nat.le_of_ble_eq_true b1
  have b2 := Nat.le_of_ble_eq_true b2
  have b3 := Nat.le_of_ble_eq_true b3
  have b4 := Nat.le_of_ble_eq_true b4
  have b5 := Nat.le_of_ble_eq_true b5
  simp only [tabOk, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := ht
  have hc : W.cnt * 24 ≤ W.sec.shSize := Nat.div_mul_le_self _ _
  -- the tables
  obtain ⟨st, s1, s2, s3, s4⟩ := syms_of (acc := []) (by omega) hS
  obtain ⟨ds, y1, y2⟩ := dyns_of (acc := []) (by omega) hY
  have r1 := rels_of (n := C.n) (acc := []) (by omega) hD
  have r2 := rels_of (n := C.n) (acc := []) (by omega) hP
  rw [List.reverse_nil, List.nil_append] at s1 y1 r1 r2
  -- the sections
  let nm : Shdr → Shdr := fun sh => { sh with shName := P.readCStr (win C.t C.n) W.str.shOffset W.str.shSize sh.shNameOff }
  have en : named (win C.t C.n) W.raw W.str = W.l1.map nm ++ nm W.sec :: W.l2.map nm := by
    unfold named Wit.raw
    rw [List.map_append, List.map_cons]
  have h6 : P.collectSymtab (win C.t C.n) (named (win C.t C.n) W.raw W.str) = .ok st := by
    rw [← hr, ← P.collectSymtab_eq, hr, en]
    refine collect_of (bs := img C.t C.n) (str := nm W.sym) ?_ ?_ ?_ ?_ (by rw [img_size]; exact b1) (by rw [img_size]; exact b2) s1
    · rw [List.all_map]
      exact a6
    · rw [List.all_map]
      exact a7
    · rw [show (nm W.sec).shType = W.sec.shType from rfl, eq_of_beq a8]
      decide
    · rw [← en]
      unfold named
      rw [List.getElem?_map, show (nm W.sec).shLink = W.sec.shLink from rfl, of_decide_eq_true a9]
      rfl
  have h7 : P.parseDynamic (win C.t C.n) W.eh W.ph (named (win C.t C.n) W.raw W.str) = .ok (ds, W.rD ++ W.rP) := by
    have q1 : P.parseRelasAux (win C.t C.n) W.oD W.rD.length 0 [] = .ok W.rD := by rw [← hr, ← P.parseRelasAux_eq]; exact r1
    have q2 : P.parseRelasAux (win C.t C.n) W.oP W.rP.length 0 [] = .ok W.rP := by rw [← hr, ← P.parseRelasAux_eq]; exact r2
    have q3 : P.parseSymsAux (win C.t C.n) W.oY W.sO W.sS W.D.length 0 [] = .ok ds := by rw [← hr, ← P.parseSymsAux_eq]; exact y1
    rw [dynW_eq, ← relO_eq q1 q2, ← symO_eq q3]
    exact hd ds W.rD W.rP
  have wide : ∀ x ∈ W.rD ++ W.rP, relaWidth W.eh.eMachine ds x = some 8 := fun x hx =>
    width_any (eq_of_beq (List.all_eq_true.mp c2 x hx)) ds
  have hp := parse_of hr (okEq_eq a1) (by simpa only [Bool.and_eq_true] using a2) (okEq_eq a3) (okEq_eq a4) (of_decide_eq_true a5) h6 h7
    (List.all_eq_true.mpr fun x hx => by rw [wide x hx]; rfl)
  refine ⟨_, hp, ?_, rfl, rfl⟩
  -- the dynamic entries
  have ents : File.dynEntries ⟨img C.t C.n, W.eh, W.ph, named (win C.t C.n) W.raw W.str, st, ds, W.rD ++ W.rP⟩ = some W.es := by
    unfold entsOk at b6
    split at b6
    · rename_i p hp
      refine entries_of hp ?_
      change parseDynEntriesAux (img C.t C.n) _ _ _ _ = _
      rw [P.parseDynEntriesAux_eq, hr]
      exact okEq_eq b6
    · cases b6
  exact {
    bytes := rfl
    frame := e1
    list := e2
    wf := c1
    wide := wide
    now := (now_of ents).trans c3
    dyn := eq_of_beq c4
    syms := by
      unfold isTab
      have hl : ∀ (l : List NativeRustc.Binary.Elf64.Sym) (i : Nat), (symRows i l).length = l.length := fun l => by
        induction l with
        | nil => intro i; rfl
        | cons s l ih => intro i; rw [symRows, List.length_cons, ih, List.length_cons]
      rw [s3, hl, s2]
      exact c8
    sorted := c9
    few := by
      rw [s2]
      exact Nat.le_of_ble_eq_true c10
    sizes := s4
    imps := (imps_eq y2).trans e3
    loader := by
      unfold File.runsWithoutLoader
      rw [show W.ph.any (·.pType == PT_INTERP) = true from c5]
      rfl
    tlsSeg := by
      split at c6
      · rename_i p hp
        exact ⟨p, hp, Nat.eq_of_beq_eq_true c6⟩
      · cases c6
    tls := by
      rw [tlsB_eq, ents, hr]
      exact eq_of_beq c7 }

#print axioms parse_fast

end ProverAsm.Runtime.X64.ParseFast
