module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the model

`readsE`, the three reads of `jumpRun`, as the code runs them: each read (`readK`, a call of
`{closure#17}`) gives its word in `K` and the machine after, or the fault; the next read runs on
that machine.

- `readsE_ok`, `readsE_err1`, `readsE_err2`, `readsE_err3`: `readsE` by the three reads' results;
- `readK_ok`, `readK_err`: a read by `inK` of its word, its machine `read`'s;
- `readK_nbump`, `readK_fit`, `readK_own`, `readK_rows`: what a read keeps and changes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Fault inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable {s : SegMem GPow} {a : Nat}

/-- **A read in `K`**: `inK` of `read`'s word, `read`'s machine. -/
theorem readK_ok {v : K} (h : inK (s.read a).1 = .ok v) : readK s a = .ok (v, (s.read a).2.2) := by
  rw [readK, kRes_eq, h]
  rfl

/-- **A read's fault**: `inK`'s. -/
theorem readK_err {e : Fault} (h : inK (s.read a).1 = .error e) : readK s a = .error e := by
  rw [readK, kRes_eq, h]
  rfl

/-- A read's machine is `read`'s. -/
theorem readK_snd {v : K} {s' : SegMem GPow} (h : readK s a = .ok (v, s')) :
    s' = (s.read a).2.2 := by
  rw [readK, kRes_eq] at h
  rcases hk : inK (s.read a).1 with e | w
  · simp [hk] at h
  · simp only [hk, ProverAsm.Model.Execute.Except.ok_bind', Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm

theorem readK_nbump {v : K} {s' : SegMem GPow} (h : readK s a = .ok (v, s')) :
    s'.seg.nbump = s.seg.nbump + 1 := by
  rw [readK_snd h]; exact Arith.Reads.nbump_read s a

theorem readK_fit {j : Nat} (hf : CountsFit (j + 1) s) {v : K} {s' : SegMem GPow}
    (h : readK s a = .ok (v, s')) : CountsFit j s' := by
  rw [readK_snd h]; exact Arith.Reads.fit_read hf a

theorem readK_own {v : K} {s' : SegMem GPow} (h : readK s a = .ok (v, s')) :
    s'.seg.own = s.seg.own := by
  rw [readK_snd h]; exact Arith.Reads.own_read s a

theorem readK_rows {v : K} {s' : SegMem GPow} (h : readK s a = .ok (v, s')) :
    s'.seg.rows = s.seg.rows := by
  rw [readK_snd h]; exact Arith.Reads.rows_read s a

theorem readK_core {v : K} {s' : SegMem GPow} (h : readK s a = .ok (v, s')) :
    SegMem.SameCore s s' := by
  rw [readK_snd h]; exact SegMem.read_core s a

variable {ac ad af : Nat}

/-- **The reads keep the segment's ranges, its cache and the g-power table.** -/
theorem readsE_core {x : K × K × K} {s3 : SegMem GPow} (h : readsE s ac ad af = .ok (x, s3)) :
    SegMem.SameCore s s3 := by
  unfold readsE at h
  rcases h1 : readK s ac with e | ⟨cv, s1⟩
  · simp [h1] at h
  rcases h2 : readK s1 ad with e | ⟨dv, s2⟩
  · simp [h1, h2] at h
  rcases h3 : readK s2 af with e | ⟨fv, s4⟩
  · simp [h1, h2, h3] at h
  simp only [h1, h2, h3, ProverAsm.Model.Execute.Except.ok_bind', Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ((readK_core h1).trans (readK_core h2)).trans (readK_core h3)

/-- **The three reads done**. -/
theorem readsE_ok {c d f : K} {s1 s2 s3 : SegMem GPow} (h1 : readK s ac = .ok (c, s1))
    (h2 : readK s1 ad = .ok (d, s2)) (h3 : readK s2 af = .ok (f, s3)) :
    readsE s ac ad af = .ok ((c, d, f), s3) := by
  simp only [readsE, h1, h2, h3, ProverAsm.Model.Execute.Except.ok_bind']

/-- **The first read's fault.** -/
theorem readsE_err1 {e : Fault} (h1 : readK s ac = .error e) : readsE s ac ad af = .error e := by
  simp only [readsE, h1]
  rfl

/-- **The second read's fault.** -/
theorem readsE_err2 {c : K} {s1 : SegMem GPow} {e : Fault} (h1 : readK s ac = .ok (c, s1))
    (h2 : readK s1 ad = .error e) : readsE s ac ad af = .error e := by
  simp only [readsE, h1, ProverAsm.Model.Execute.Except.ok_bind', h2]
  rfl

/-- **The third read's fault.** -/
theorem readsE_err3 {c d : K} {s1 s2 : SegMem GPow} {e : Fault} (h1 : readK s ac = .ok (c, s1))
    (h2 : readK s1 ad = .ok (d, s2)) (h3 : readK s2 af = .error e) :
    readsE s ac ad af = .error e := by
  simp only [readsE, h1, h2, ProverAsm.Model.Execute.Except.ok_bind', h3]
  rfl

/-- `inK`'s fault is `NotInK`: tag `2`. -/
theorem inK_err_tag {x : E} {e : Fault} (h : inK x = .error e) : faultTag e = 2 := by
  unfold inK at h
  split at h
  · cases h
  · cases h; rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
