//! Immutable maps and sets. See `map`, `set`, `rc`, and (with `gc`) `gc` modules for details.

#![cfg_attr(not(any(feature = "rayon", feature = "pool", feature = "gc")), no_std)]

extern crate alloc;

#[doc(hidden)]
pub mod avl;
#[doc(hidden)]
pub mod chunk;
#[cfg(feature = "gc")]
pub mod gc;
pub mod map;
pub mod ptr;
pub mod rc;
pub mod set;

#[cfg(test)]
mod tests;
