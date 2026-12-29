module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Vals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(c)`'s frame

`written(c)` runs its cuts (`ObsC.Cuts`) as `ObsAB`'s do (`ObsAB.Kit`): `At2` over the entry's
registers alone, the piece's context `ObsAB.PC` with the model `r.s` and the cells, the memory
facts in each cut's `Q` (`MulMid`). Beside `ObsAB`'s ghosts (`PC.Gh`: the frame, the segment,
`aa`, `ab`), every cut of `written(c)` keeps `ac` in ghost 58 (`GhC`), the frame's words at `48`
and `96`.

- `gC0`, `gC0_gh`, `gC0_fixed`: the entry's ghosts;
- `entry_at`: the entry 4576 is at the cut `C0`;
- `Post`: the piece's end (`ObsCSpec`'s), over the model `r.s`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB (PC AtP AtP.mk)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The ghosts every cut of `written(c)` keeps**: `ObsAB`'s, and `ac` in ghost 58. -/
structure GhC (r : PC) (g : Nat → BitVec 64) : Prop extends r.Gh g where
  ac : g 58 = BitVec.ofNat 64 r.ac

/-- **The entry's ghosts**: `ObsAB`'s, and `ac` in ghost 58. -/
def gC0 [Kraken.Labels] (r : PC) (j : Nat) : BitVec 64 :=
  if j = 58 then BitVec.ofNat 64 r.ac else r.gE j

/-- **`written(c)`'s end**, from the model `s`: `reads`' entry (8895) if `c` is not written, at
the machine `observe` leaves; else `written(a)`'s entry, 6275 if `a` is in the first own range,
6287 if not; or a stop entry (`ObsCSpec`'s). -/
def Post [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 8895) ∧ (s.observe ac).1.state ≠ .written ∧
    ReadsPre c false aa ab ac (s.observe ac).2 st.data) ∨
  (((st.pc = Host.addrOf (k + 6275) ∧ inRange (s.observe ac).2.seg.own.1 aa) ∨
      (st.pc = Host.addrOf (k + 6287) ∧ ¬ inRange (s.observe ac).2.seg.own.1 aa)) ∧
    (s.observe ac).1.state = .written ∧ ObsAPre c aa ab ac (s.observe ac).2 st.data) ∨
  ρ.Stp st

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC}

namespace PC

theorem gC0_gh (P : r.Pre) : GhC r (gC0 r) where
  toGh := by
    have hg := ObsAB.PC.gE_gh (r := r) P
    exact ⟨hg.base, hg.sa, hg.aa, hg.ab, hg.al⟩
  ac := by simp [gC0]

theorem gC0_fixed (P : r.Pre) : Fixed r.m0 8 (gC0 r) := by
  have hf := ObsAB.PC.gE_fixed (r := r) P
  refine ⟨fun q ↦ ?_, hf.ret, hf.base⟩
  have : q.idx ≠ 58 := by cases q <;> decide
  simp only [gC0, this, ↓reduceIte]
  exact hf.regs q

/-- **The entry's state matches `C0`.** -/
theorem entry_match (P : r.Pre) : Match (C0.envAt k (gC0 r) r.m) C0.S r.m := by
  have hg := gC0_gh P
  have hfx := gC0_fixed P
  have hrs : C0.rs = ObsAB.rsFS ++ [] := rfl
  have b0 := ObsAB.PC.base0 (k := k) hrs hg.toGh (d := r.m)
  have b1 := ObsAB.PC.base1 (k := k) hrs hg.toGh (d := r.m)
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [C0, mk, keepR, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf r.m = (C0.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.pre.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg r.m .r10 = (C0.envAt k _ r.m).base 1 + BitVec.ofInt 64 0
      rw [b1, P.pre.r10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .rbp).symm
    · exact (hfx.regs .r15).symm
  · simp only [C0, mk, eW, List.mem_cons, List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((C0.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (C0.envAt k _ r.m)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.pre.segW)) ?_ i hi
      show ((C0.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact known_of_wordAt (FrameAddress.frameW P.pre.aaW)
        (by show (gC0 r 56).toNat = _; rw [hg.aa]
            exact toNat_ofNat_of_wordAt P.pre.aaW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW P.pre.abW)
        (by show (gC0 r 57).toNat = _; rw [hg.ab]
            exact toNat_ofNat_of_wordAt P.pre.abW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW P.pre.acW48)
        (by show (gC0 r 58).toNat = _; rw [hg.ac]
            exact toNat_ofNat_of_wordAt P.pre.acW48 le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW P.pre.acW)
        (by show (gC0 r 58).toNat = _; rw [hg.ac]
            exact toNat_ofNat_of_wordAt P.pre.acW le_rfl) i hi

/-- **The entry is at `C0`** (4576), the facts `Q` given. -/
theorem entry_at (P : r.Pre) {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : Q (gC0 r) r.m) :
    AtP k r C0 Q (gC0 r) ⟨r.m, Host.addrOf (k + C0.i)⟩ :=
  AtP.mk rfl (gC0_fixed P) (ObsAB.PC.entry_wf P (B := C0) rfl (gC0_gh P).toGh)
    (entry_match P) hQ

end PC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC
