module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopHash
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the lookup's first group (670 to 525)

- `TabIn`: `stream_of`, a table with a block of the function's, its control bytes in what the loop keeps of the memory;
- `ProbeG`: the ghosts at the probe's group `n` of a name's hash (`RawTable.probeAt`);
- `h670_step`: the hash's finish (`strFoldHash`), to the probe's group `0` (525). The empty table (`mask = 0`, over the
  static group, `p525s`) is not covered.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **`stream_of`** at `ctrl`, with a block. -/
structure TabIn (bl : List Region) (M : DataMem → Prop) (ctrl : BitVec 64) (t : HashTable.RawTable String Nat)
    (tm : String → Option Nat) : Prop where
  rep : t.Rep strFoldHash tm
  blk : (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (t.mask + 1)),
    HashTable.ctrlOff 24 (t.mask + 1) + t.mask + 1 + 16) ∈ bl
  bytes : ∀ d, M d → ∀ j < HashTable.ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)

/-- **The ghosts at the probe's group `n`** for the name `s`: the hash (99), the position before the mask (97), the
stride (98), the next name (121) and the name's pops (123). -/
structure ProbeG (g1 : Nat → BitVec 64) (e p : BitVec 64) (s : String) (v : Nat) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (n : Nat) (g : Nat → BitVec 64) : Prop where
  gh : HshG g1 e p s.utf8ByteSize g
  ctrl : g 62 = ctrl
  mask : g 63 = BitVec.ofNat 64 t.mask
  hash : g 99 = BitVec.ofNat 64 (strFoldHash s)
  pos : g 97 &&& g 63 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n)
  stride : g 98 = BitVec.ofNat 64 (16 * n)
  next : g 121 = e + BitVec.ofNat 64 24
  cnt : g 123 = BitVec.ofNat 64 v

/-- The hash's value at 670. -/
def hfS : Sym := .bin .xor .W64 (.bin .mulhi .W64 fkS (.var 92)) (.bin .mul .W64 fkS (.var 92))

def σFin : List (Nat × Sym) :=
  [(97, hfS), (98, .lit 0), (99, hfS), (123, .load 12 16 8), (121, .bin .add .W64 (.lit 24) (.var 73)),
    (124, .bin .add .W64 (.var 62) (.bin .and .W64 hfS (.var 63)))]

end

public section

theorem ok_H : edgeOk2 σFin h670 p525 12 wk670.S0 lim0 = true := ok_h670F

theorem hfS_eval [Kraken.Labels] {E : Env} {s : String}
    (h : E.vars 92 = BitVec.ofNat 64 (bytesHash s s.utf8ByteSize) ^^^ BitVec.ofNat 64 255) :
    hfS.eval E = BitVec.ofNat 64 (strFoldHash s) := by
  have h2 : hfS.eval E = foldB (BitVec.ofNat 64 (bytesHash s s.utf8ByteSize)) (BitVec.ofNat 64 255) := by
    show BinOp.apply .xor .W64 (BinOp.apply .mulhi .W64 foldK (E.vars 92))
      (BinOp.apply .mul .W64 foldK (E.vars 92)) = _
    rw [h, BitVec.xor_comm (BitVec.ofNat 64 (bytesHash s s.utf8ByteSize))]
    unfold foldB
    generalize BinOp.apply .mulhi .W64 foldK
      (BitVec.ofNat 64 255 ^^^ BitVec.ofNat 64 (bytesHash s s.utf8ByteSize)) = y
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [h2]
  exact foldB_fin s (utf8_len s).symm

theorem and_ofNat (a b : Nat) : BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_mod_two_pow]

theorem probeAt_le (t : HashTable.RawTable String Nat) (h n : Nat) : t.probeAt h n ≤ t.mask := by
  cases n <;> exact Nat.and_le_right

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState} {ctrl : BitVec 64} {t : HashTable.RawTable String Nat}
  {tm : String → Option Nat}

/-- **A group of the table**: the 16 control bytes from bucket `q`. -/
theorem group_win {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' bl d) (hT : TabIn bl M ctrl t tm) {q : Nat}
    (hq : q ≤ t.mask) : NoWrap (ctrl + BitVec.ofNat 64 q) 16 ∧ Mapped d.dmem (ctrl + BitVec.ofNat 64 q) 16 ∧
      ∀ i < 16, c.fr.Heapish (ctrl + BitVec.ofNat 64 q + BitVec.ofNat 64 i) := by
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt hT.blk (o := HashTable.ctrlOff 24 (t.mask + 1) + q) (n := 16)
    (by show _ ≤ HashTable.ctrlOff 24 (t.mask + 1) + t.mask + 1 + 16; omega) (by decide)
  have ha : ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (t.mask + 1)) +
      BitVec.ofNat 64 (HashTable.ctrlOff 24 (t.mask + 1) + q) = ctrl + BitVec.ofNat 64 q := by
    rw [← addr_add, BitVec.sub_add_cancel]
  simp only [ha] at w1 w2 w3
  exact ⟨w1, w2, w3⟩

variable {X : Region} {o : Nat} {e p : BitVec 64} {s : String}

/-- **670's step**: the hash finished and the name's pops loaded, to the probe's first group (525). -/
theorem h670_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s)
    (hT : TabIn bl M ctrl t tm) (h62 : g1 62 = ctrl) (h63 : g1 63 = BitVec.ofNat 64 t.mask) {v : Nat}
    (hv : ∀ d, M d → WordAt d (e + BitVec.ofNat 64 16) 8 v)
    (hA : AtD k c D h670 (P670 c g0 g1 bl M e p s) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', ProbeG g1 e p s v ctrl t 0 g' ∧
      AtD k c D p525 (PAft c g0 bl M) g' st') st := by
  have hP : P670 c g0 g1 bl M e p s g st.data := hA.p
  have hf : hfS.eval (h670.envAt k g st.data) = BitVec.ofNat 64 (strFoldHash s) :=
    hfS_eval (E := h670.envAt k g st.data) hP.st
  have hb12 : (h670.envAt k g st.data).base 12 = e :=
    (Env.base_eq (show (h670.envAt k g st.data).regions[12]? = some (g 73, 24) from rfl)).trans hP.gh.ent
  have l16 : (h670.envAt k g st.data).load 12 16 8 = BitVec.ofNat 64 v := load12 hb12 rfl (hv _ hP.mem)
  have k62 : g 62 = ctrl := (hP.gh.keep 62 (by decide)).trans h62
  have k63 : g 63 = BitVec.ofNat 64 t.mask := (hP.gh.keep 63 (by decide)).trans h63
  have hpos : BitVec.ofNat 64 (strFoldHash s) &&& BitVec.ofNat 64 t.mask =
      BitVec.ofNat 64 (t.probeAt (strFoldHash s) 0) := and_ofNat _ _
  have h124 : gOf σFin (h670.envAt k g st.data) 124 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) 0) := by
    show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (hfS.eval (h670.envAt k g st.data)) (g 63)) = _
    rw [hf, k62, k63]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hpos]
  refine At2.walk hp hA wk670 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hB := edge_D he (A := h670) (B := p525) (mA := [(73, 24)]) (mB := [(124, 16)]) rfl rfl rfl rfl rfl rfl
    (σ := σFin) (by decide) ok_H hA hP.toPAft H.held hm hpc
    (fun hL _ ↦ by
      obtain ⟨σ', hrt⟩ := hL.rt
      obtain ⟨w1, w2, w3⟩ := group_win hrt hT (probeAt_le t (strFoldHash s) 0)
      rw [← h124] at w1 w2 w3
      exact fresh_blk he hl (A := h670) (more := [(73, 24)]) rfl rfl hA (w := 124) rfl rfl (rs2_gOf (by decide))
        (by decide) w1 w2 w3)
    (fun q hq ↦ by
      simp only [p525, both, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact (BitVec.add_zero _).symm
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (BinOp.apply .and .W64 (hfS.eval (h670.envAt k g st.data)) (g 63)) (g 62) =
          BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (hfS.eval (h670.envAt k g st.data)) (g 63))
        generalize BinOp.apply .and .W64 (hfS.eval (h670.envAt k g st.data)) (g 63) = y
        simp only [BinOp.apply, low_W64, ext_W64]
        exact BitVec.add_comm _ _)
  have hg : HshG g1 e p s.utf8ByteSize (gOf σFin (h670.envAt k g st.data)) :=
    { keep := fun j hj ↦ (gOf_below (n := 97) (by decide) (by omega)).trans (hP.gh.keep j hj)
      fin := (gOf_off rfl).trans hP.gh.fin
      ent := (gOf_off rfl).trans hP.gh.ent
      len := (gOf_off rfl).trans hP.gh.len
      ptr := (gOf_off rfl).trans hP.gh.ptr }
  have hG : ProbeG g1 e p s v ctrl t 0 (gOf σFin (h670.envAt k g st.data)) :=
    { gh := hg
      ctrl := (gOf_off rfl).trans k62
      mask := (gOf_off rfl).trans k63
      hash := hf
      pos := by
        show hfS.eval (h670.envAt k g st.data) &&& g 63 = _
        rw [hf, k63, hpos]
      stride := rfl
      next := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 73) = _
        rw [hP.gh.ent]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact BitVec.add_comm _ _
      cnt := l16 }
  exact .done _ ⟨_, hG, hB⟩

#guard_axioms h670_step

end

end ProverX64V3Clmul.Execute.ExecOnce
